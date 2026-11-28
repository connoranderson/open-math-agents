"""Refute an LRAT formula with a short listed set of binary branch variables.

Every local proof discharges all of its branch assumptions against the original
input. The tree is recombined with one reverse-unit-propagation step per split.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,time
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('cnf',type=Path);p.add_argument('directory',type=Path)
p.add_argument('pivots',nargs='+',type=int);p.add_argument('--cadical',type=Path,required=True)
p.add_argument('--compressed', action='store_true');p.add_argument('--mapping',type=Path);p.add_argument('--next',type=int);p.add_argument('--seconds',type=int,default=600)
a=p.parse_args();base=Path(__file__).resolve().parent;d=a.directory;d.mkdir(parents=True,exist_ok=True)
lines=a.cnf.read_text().splitlines();_,_,vars,count=lines[0].split();count=int(count);assert count==len(lines)-1
inputs=list(map(int,a.mapping.read_text().split())) if a.mapping else list(range(1,count+1));assert len(inputs)==count
next_id=a.next or count+1
if min(a.pivots)<=0 or len(a.pivots)!=len(set(a.pivots)):raise ValueError('Expected distinct positive variables')
def integer(k):
    v=2*abs(k)+(k<0);o=bytearray()
    while v>=128:o.append(128|v&127);v>>=7
    o.append(v);return bytes(o)
def action(i,clause,deps):
    return b'a'+integer(i)+b''.join(map(integer,clause))+b'\0'+b''.join(map(integer,deps))+b'\0'
result_path=d/('combined.binlrat.zst' if a.compressed else 'combined.binlrat')
manifest=d/'complete.json'
job={'formula':hashlib.sha256(a.cnf.read_bytes()).hexdigest(), 'pivots':a.pivots,
     'mapping':hashlib.sha256(a.mapping.read_bytes()).hexdigest() if a.mapping else None,
     'next':next_id,'compressed':a.compressed}
if result_path.exists() and manifest.exists():
    previous=json.loads(manifest.read_text())
    if previous['job'] != job:raise ValueError('Output directory belongs to a different cube problem')
    print('Reusing completed certificate at',result_path,flush=True)
    raise SystemExit(0)
building=d/('building-'+result_path.name)
with building.open('wb') as output:
    pack=subprocess.Popen(['zstd','-q','-3','-T1','-c'],stdin=subprocess.PIPE,stdout=output) if a.compressed else None
    writer=pack.stdin if pack else output
    def prove(path):
        global next_id
        if len(path)<len(a.pivots):
            v=a.pivots[len(path)]
            lo=prove(path+[-v]);hi=prove(path+[v]);block=next_id;next_id+=1
            writer.write(action(block,[-v for v in path],[lo,hi]));return block
        local=d/'local.cnf';trace=d/'local.binlrat';mapping=d/'map.txt';trim=d/'trim.binlrat'
        with local.open('w') as f:
            print('p cnf',vars,count+len(path),file=f)
            f.write('\n'.join(lines[1:])+'\n');f.writelines(f'{v} 0\n' for v in path)
        mapping.write_text('\n'.join(map(str,inputs+[0]*len(path)))+'\n');t=time.monotonic()
        with (d/'solver.log').open('w') as f:
            res=subprocess.run([a.cadical,'-q','--lrat','-t',str(a.seconds),local,trace],stdout=f)
        if res.returncode!=20:raise RuntimeError(f'Cube {path} returned {res.returncode}')
        writer.flush()
        trimmer=subprocess.Popen([base/'trim_mmap',str(count+len(path)),trace],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
        lift=subprocess.run([base/'lift_many',str(next_id),','.join(map(str,path)),mapping,'/dev/stdin'],stdin=trimmer.stdout,stdout=writer,stderr=subprocess.PIPE,check=True)
        if trimmer.wait():raise RuntimeError('Could not trim local certificate')
        next_id,block=map(int,lift.stderr.split());print(path,block,round(time.monotonic()-t,2),flush=True);return block
    final=prove([]);writer.flush()
    if pack:
        writer.close()
        if pack.wait():raise RuntimeError('Compression failed')
    print('empty',final,'next',next_id,flush=True)
building.replace(result_path)
new=d/'complete.new.json'
new.write_text(json.dumps({'job':job,'final':final,'next':next_id})+'\n')
new.replace(manifest)
