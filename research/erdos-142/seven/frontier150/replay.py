"""Independently recheck archived positive UNSAT cores against encode.py."""
import argparse,lzma,random,time
from pathlib import Path
from pysat.solvers import Solver
from encode import encode
p=argparse.ArgumentParser()
p.add_argument('directory',type=Path)
p.add_argument('--offset',type=int,choices=[0,50],required=True)
p.add_argument('--samples',type=int)
p.add_argument('--engine',default='minisat22')
cfg=p.parse_args()
base=cfg.directory
def rows(stem):return lzma.decompress((base/(stem+'.xz')).read_bytes()).decode().splitlines()
upper=dict(tuple(map(int,l.split())) for l in (base/'shao.dat').read_text().splitlines())
vs,cnf=encode(upper)
masks=[int(l,16) for l in rows('cores50-'+str(cfg.offset)+'.dat')]
if cfg.samples:
    masks=random.Random(731501+cfg.offset).sample(masks,min(len(masks),cfg.samples))
started=time.monotonic()
def assumptions(mask,reverse=False):
    return [(50-i if reverse else i+1)+cfg.offset for i in range(50) if mask>>i&1]
with Solver(name=cfg.engine,bootstrap_with=cnf) as solver:
    for pos,mask in enumerate(masks,1):
        x=assumptions(mask)
        if solver.solve(assumptions=x):
            raise SystemExit('Satisfiable alleged obstruction at index '+str(pos))
        solver.add_clause([-i for i in x])
        if cfg.offset==50:
            solver.add_clause([-i for i in assumptions(mask,True)])
        if pos%1000==0:print(pos,'of',len(masks),'checked',round(time.monotonic()-started,1),'s',flush=True)
print('verified',len(masks),'UNSAT cores for block offset',cfg.offset,cfg.engine,round(time.monotonic()-started,1),'s')
