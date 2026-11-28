import os,json,itertools,subprocess,sys,time,hashlib
from pathlib import Path
source=Path(sys.argv[1]);out=Path(sys.argv[2]);bits=list(map(int,sys.argv[3].split(',')))
limit=int(sys.argv[4]);base=Path(__file__).resolve().parent
out.mkdir(exist_ok=True)
head,body=source.read_text().split('\n',1);_,_,v,counts=head.split()
for pattern in itertools.product((0,1),repeat=len(bits)):
    name=''.join(map(str,pattern));cnf=out/(name+'.cnf');proof=out/(name+'.binlrat');log=out/(name+'.json')
    if log.exists() and json.loads(log.read_text()).get('checked'):continue
    pins=[x if b else -x for x,b in zip(bits,pattern)]
    cnf.write_text(f'p cnf {v} {int(counts)+len(pins)}\n'+body+''.join(f'{x} 0\n' for x in pins))
    t=time.monotonic()
    s=subprocess.run([os.environ['CADICAL'],'-q','--lrat','-t',str(limit),cnf,proof],capture_output=True,text=True)
    ok=False;msg=''
    if s.returncode==20:
        c=subprocess.run([os.environ['LEAN'],'--run',base/'VerifyLRAT.lean',cnf,proof],capture_output=True,text=True)
        if c.returncode or 'LRAT.check = true' not in c.stdout:raise RuntimeError(c.stdout+c.stderr)
        ok=True;msg=c.stdout.strip()
    rec=dict(pins=pins,checked=ok,status=s.returncode,message=msg,seconds=round(time.monotonic()-t,2),source=hashlib.sha256(source.read_bytes()).hexdigest(),formula=hashlib.sha256(cnf.read_bytes()).hexdigest())
    if ok:rec['proof']=hashlib.file_digest(proof.open('rb'),'sha256').hexdigest()
    log.write_text(json.dumps(rec)+'\n')
    print(name,s.returncode,msg,rec['seconds'],flush=True)
    if s.returncode==10:(out/(name+'.model')).write_text(s.stdout)
    if proof.exists():proof.unlink()
    cnf.unlink()
