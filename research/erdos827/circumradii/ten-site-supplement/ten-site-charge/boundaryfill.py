from collections import Counter
from pathlib import Path
import json
from surface_embedding import analyze
data=json.loads(Path('boundary_valid.json').read_text());out=Counter();empty=[]
for f,r,par in data:
 _,_,_,_,_,_,_,z,axes=analyze(f,r,return_axes=True)
 possible={tuple(a+b for a,b in zip(z[0],v)) for v in axes}
 for i in [1,2]:possible&={tuple(a+b for a,b in zip(z[i],v))for v in axes}
 out[max(max(t)for t in f)+1,bool(possible)]+=1
 if not possible:empty.append([f,r,par])
print('boundary face forced by known unit incidences',out)
Path('boundary_unfilled.json').write_text(json.dumps(empty,separators=(',',':'))+'\n')

assert not empty
