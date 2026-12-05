from pathlib import Path
import json
from surface_embedding import analyze
from closed_types import rels
def cpp(x):
 if isinstance(x,list):return '{'+','.join(cpp(v)for v in x)+'}'
 return str(x)
types=json.loads(Path('closed_types.json').read_text())
B=1
for fs,r in json.loads(Path('boundary4retained4.json').read_text()):
 *_,par,z=analyze(fs,r)
 if len(par)<=B:types.append([len(z),fs,list(par),rels(z)])
s=['vector<Type> types={']
for n,f,par,rel in types:s+=['Type{'+','.join(cpp(x) for x in [n,f,rel])+'},']
s+=['};'];Path('b4types.inc').write_text('\n'.join(s))
