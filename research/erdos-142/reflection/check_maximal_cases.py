from pathlib import Path
import hashlib,json,os,subprocess,sys,time
p=Path(__file__).resolve().parent
n=int(sys.argv[1]);seconds=int(sys.argv[2])
solver=os.environ['CADICAL'];lean=os.environ['LEAN']
out=p/f'maximal-cases-{n}'
out.mkdir(exist_ok=True)
# Every 64-point symmetric core has a smallest element between 1 and n//2-31.
for first in [*range(n//2-32+1,0,-1)]:
    stem=f'extras-5-{n}-64-69-116-maximal-first{first}'
    env=os.environ|{'FIRST_ORBIT':str(first),'OUTPUT_DIR':str(p)}
    subprocess.run([sys.executable,p/'multi_extra.py','5',str(n),'64','69','116','maximal'],env=env,check=True,stdout=subprocess.DEVNULL)
    cnf=p/(stem+'.cnf');prf=out/(stem+'.lrat')
    log=out/f'first-{first:02d}.json'
    digest=hashlib.file_digest(cnf.open('rb'),'sha256').hexdigest()
    if log.exists():
        prev=json.loads(log.read_text())
        if prev.get('checked') and prev['formula']==digest:continue
    t=time.monotonic()
    proc=subprocess.run([solver,'-q','-t',str(seconds),'--lrat',cnf,prf],capture_output=True,text=True)
    rec=dict(first=first,formula=digest,status=proc.returncode,checked=False)
    if proc.returncode==20:
        check=subprocess.run([lean,'--run',p/'VerifyLRAT.lean',cnf,prf],capture_output=True,text=True)
        if check.returncode or 'LRAT.check = true' not in check.stdout:raise RuntimeError(check.stdout+check.stderr)
        rec.update(checked=True,proof=hashlib.file_digest(prf.open('rb'),'sha256').hexdigest(),message=check.stdout.strip())
    if proc.returncode==10:(out/f'first-{first:02d}.model').write_text(proc.stdout)
    rec['seconds']=round(time.monotonic()-t,2);log.write_text(json.dumps(rec)+'\n')
    print(first,rec['status'],rec.get('message',''),rec['seconds'],flush=True)
    if prf.exists():prf.unlink()
