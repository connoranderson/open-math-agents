"""Replay the full 12-selected-point layer of the canonical 212-point cover."""
import importlib.util,sys
from pathlib import Path
d=Path(__file__).resolve().parent
def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj)
    return obj
search=module('replayer',d.parent/'r3-212'/'replay.py')
import json,subprocess
def main():
    data=subprocess.check_output([sys.executable,str(d/'generate.py')],text=True)
    cube=[row for row in map(json.loads,data.splitlines()) if len(row['fixed_in'])==12]
    assert len(cube)==32
    for row in cube:
        r=search.run('./checker',row['chunk_id'],row['fixed_in'],row['fixed_out'])
        assert r['status']=='UNSAT'
        print(row['chunk_id'],r['subcases'],r['recursive_calls'],flush=True)
if __name__=='__main__':main()
