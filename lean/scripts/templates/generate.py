"""Derive Lean data modules from templates.json and compare them with the supplied files."""
from pathlib import Path
import json,sys
def chunks(t):
    for i in range(0,len(t),5):
        yield ', '.join(f'({k},{x},{y})' for k,x,y in t[i:i+5])
def bag(t):
    if not t:return '[]'
    return '['+',\n      '.join(chunks(t))+']'
def name(t):
    return f"{t['w']}_{t['h']}"
def emit(t):
    w,h,g=t['w'],t['h'],t['g']
    def row(a,b,c):
        return '⟨'+',\n     '.join([bag(t[k]) for k in [a,b,c]])+'⟩'
    s=row('NW','NE','N')
    if t['both']:
        kind,mode,run='Grid','Plane','four_checks'
        body='⟨'+s+',\n   '+row('SW','SE','S')+',\n   '+row('W','E','M')+'⟩'
    else:
        kind,mode,run='Row','Line','one_direction'
        body=s
    a=name(t)
    return f"""private def layout_{a} : {kind} :=
  {body}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cover_{a} : {mode} {w} {h} {g} := by
  apply {run} layout_{a}
  decide +kernel

"""
def bundle(templates):
    return 'import Cube12.Checker\n\nnamespace Cube12\n\n'+''.join(map(emit,templates))+'end Cube12\n'
def produce(ts):
    d={(t['w'],t['h']):t for t in ts}
    assert len(d)==len(ts)==52
    groups={}
    for h in range(2,7):
        groups['Line'+str(h)]=[d[w,h] for w in range(2,8)]
    groups['Line7']=[d[7,7]]
    for w in range(8,13):
        groups['Plane'+str(w)]=[d[w,h] for h in range(7,w+1)]
    groups['Plane13']=[d[13,13]]
    return {n+'.lean':bundle(group) for n,group in groups.items()}

if __name__=='__main__':
    if not __debug__:sys.exit('Enable Python assertions.')
    here=Path(__file__).resolve().parent
    data=json.loads((here/'templates.json').read_bytes())['templates']
    sources=produce(data)
    for name,text in sources.items():
        assert text.encode('utf-8')==(here.parents[1]/'Cube12'/name).read_bytes(),name
    print('PASS',len(sources),'Lean data modules matched all',len(data),'templates.')
