"""Proof certificates and a construction for rectangles of sides >= 2. Python 3.10+.
Run without arguments to recheck every template, or supply width and height to print a packing.
"""
from pathlib import Path
import json
from itertools import product
from collections import Counter
import sys

def norm(cells):
    x0=min(x for x,y in cells)
    y0=min(y for x,y in cells)
    return tuple(sorted((x-x0,y-y0) for x,y in cells))

def step(f):
    x,y,z=f
    yield ((1,0),(-z,y,x))
    yield ((0,1),(x,-z,y))
    yield ((-1,0),(z,y,-x))
    yield ((0,-1),(x,z,-y))

def folds(p):
    q={p[0]:(1,2,3)}
    todo=[p[0]]
    while todo:
        x,y=todo.pop()
        for (a,b),orient in step(q[x,y]):
            t=x+a,y+b
            if t in q:
                if q[t]!=orient:return False
            elif t in p:
                q[t]=orient
                todo.append(t)
    return len({f[2] for f in q.values()})==6

def all_shapes():
    shapes={((0,0),)}
    for _ in range(5):
        shapes={norm(sh+((x+u,y+v),)) for sh in shapes for x,y in sh
          for (u,v),z in step((1,2,3)) if (x+u,y+v) not in sh}
    assert len(shapes)==216
    return sorted(filter(folds,shapes))

def orbits(p):
    return sorted({norm([(a*x,b*y) if xy else (b*y,a*x) for x,y in p])
                for a,b,xy in product([1,-1],[1,-1],[True,False])})

shapes=all_shapes()
reps=sorted({orbits(x)[0] for x in shapes})
assert len(shapes)==64 and len(reps)==11

path=Path(__file__).resolve().with_name("templates.json")
source=json.loads(path.read_bytes())
assert source["nets"]==json.loads(json.dumps(reps))

def form(k):
    assert type(k) is int and 0<=k<=88
    if k==88:return [(0,0)]
    ps=reps[k//8]
    return [((-1 if k&4 else 1)*(y if k&1 else x),
             (-1 if k&2 else 1)*(x if k&1 else y)) for x,y in ps]
forms=[form(k) for k in range(89)]
assert {norm(t) for t in forms[:-1]}==set(shapes)

tags={'NW':(0,0),'NE':(1,0),'SW':(0,1),'SE':(1,1),
      'N':(2,0),'S':(2,1),'W':(0,2),'E':(1,2),'M':(2,2)}
def indices(repeat,n):
    if repeat==2:return range(n)
    return [repeat*n]
def positions(t,i,j):
    for key,(u,v) in tags.items():
        for a,b in product(indices(u,i),indices(v,j)):
            for k,x,y in t[key]:
                assert type(x) is type(y) is type(k) is int and 0<=k<=88
                yield k,x+6*a,y+6*b

def packing(t,i,j,swap=False):
    w,h=t['w']+6*i,t['h']+6*j
    assert i>=0 and j>=0 and (t["both"] or j==0)
    R={}
    used=holes=0
    for k,x,y in positions(t,i,j):
        if k==88:holes+=1
        else:used+=1
        for a,b in forms[k]:
            p=(x+a,y+b)
            assert 0<=p[0]<w and 0<=p[1]<h and p not in R,(w,h,p)
            R[p]=0 if k==88 else used
    assert holes==t['g']<=12 and 6*used+holes==len(R)==w*h
    if swap:return {(y,x):v for (x,y),v in R.items()}
    return R

templates={(t['w'],t['h']):t for t in source['templates']}
def select(w,h):
    if min(w,h)<2:raise ValueError('both sides must be at least 2')
    a,b,u=w,h,False
    if b>a:a,b,u=b,a,True
    if b<=6:
        x=2+(a-2)%6
        return templates[x,b], (a-x)//6,0,u
    x,y=7+(a-7)%6,7+(b-7)%6
    if x<y:x,y,a,b,u=y,x,b,a,not u
    if x==y==7:
        if b==7:return templates[7,7],(a-7)//6,0,u
        x=y=13
    return templates[x,y],(a-x)//6,(b-y)//6,u

def construct(w,h):
    return packing(*select(w,h))

alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
def label(i,d):
    if i==0:return '.'*d
    s=''
    for j in range(d):
        s=alphabet[(i-1)%62]+s
        i=(i-1)//62+1
    assert i==1
    return s
def display(w,h):
    R=construct(w,h)
    d=1
    while max(R.values())>62**d:d+=1
    sep=' ' if d>1 else ''
    print(w,'x',h,'|',max(R.values()),'nets |',sum(x==0 for x in R.values()),'uncovered')
    for y in range(h):
        print(sep.join(label(R[x,y],d) for x in range(w)))

def panels(t):
    # Persistent symbol for each tile across the two or four evaluations.
    # The four symbols on singleton holes specify their corner groups.
    legend=[]
    key={}
    k=0
    for tag in tags:
        letters=[]
        for idx,(piece,x,y) in enumerate(t[tag]):
            if piece==88:ch=dict(NW='.',NE=',',SW='+',SE='*')[tag]
            else:
                ch=alphabet[k]
                k+=1
            key[tag,idx]=ch
            letters.append(ch)
        if letters:legend.append(tag+'='+''.join(letters))
    def one(i,j):
        w,h=t['w']+i*6,t['h']+j*6
        R={}
        for tag,(u,v) in tags.items():
            if (u==2 and not i) or (v==2 and not j):continue
            for idx,(piece,x,y) in enumerate(t[tag]):
                a=x+6*i*(u==1)
                b=y+6*j*(v==1)
                for p,q in forms[piece]:
                    assert (a+p,b+q) not in R
                    R[a+p,b+q]=key[tag,idx]
        assert len(R)==w*h
        return [str(w)+'x'+str(h)]+[''.join(R[x,y] for x in range(w))for y in range(h)]
    for j in range(2 if t['both'] else 1):
        for l,r in zip(one(0,j),one(1,j)):print(l.ljust(t['w']+4)+r)
        print()
    print(' '.join(legend))
def atlas():
    print('CUBE NET CERTIFICATES  |  6-cell tiles use A-Z, a-z, 0-9')
    print('Singleton marks move with their group: NW .    NE ,    SW +    SE *')
    print('Read each pair from left to right; the lower pair is shifted vertically.')
    print('Labels are local to one template. Case matters.')
    focus=[(7,7),(13,13),(11,11),(8,7),(10,8),(11,10)]
    for w,h in focus+sorted(set(templates)-set(focus)):
        t=templates[w,h]
        print('\n'+'-'*52)
        print('Base',w,'x',h,'| gaps',t['g'],'| extend','X and Y' if t['both'] else 'X')
        print()
        panels(t)

def main():
    if not __debug__:sys.exit('Enable Python assertions.')
    if sys.argv[1:]==['--atlas']:
        atlas()
        return
    if len(sys.argv)==3:
        display(int(sys.argv[1]),int(sys.argv[2]))
        return
    assert len(sys.argv)==1
    single={(w,h) for h in range(2,7) for w in range(2,8)}|{(7,7)}
    double={(w,h) for w in range(8,13) for h in range(7,w+1)}|{(13,13)}
    assert set(templates)==single|double and len(source['templates'])==52
    print('Cube nets:',len(reps),'free /',len(shapes),'oriented')
    print('width height mode | gaps | nets in the base and in each transfer')
    count=0
    for (w,h),t in templates.items():
        assert t["both"]==((w,h) in double)
        assert not any(k==88 for a in ("N","S","W","E","M") for k,x,y in t[a])
        if not t['both']:assert not any(t[a] for a in ('SW','SE','S','W','E','M'))
        for i,j in product(range(2),range(2 if t["both"] else 1)):
            packing(t,i,j)
            count+=1
        sizes=[sum(k!=88 for tag in group for k,x,y in t[tag]) for group in (
            ('NW','NE','SW','SE'),('N','S'),('W','E'),('M',))]
        assert sizes==[(w*h-t["g"])//6,h,w if t['both'] else 0,6 if t['both'] else 0]
        print(f"{w:2d} {h:2d} {'XY' if t['both'] else 'X ':2s} | {t['g']:2d} |",*sizes)
    assert count==146
    print('PASS all',len(templates),'templates and',count,'corner evaluations')
    for w,h in product(range(2,40),repeat=2):
        R=construct(w,h)
        assert all(0<=x<w and 0<=y<h for x,y in R) and len(R)==w*h
    print('Additional construction tests passed for all 1444 ordered sizes from 2 to 39.')
    print('The proof for unbounded sizes uses the recurrence in the accompanying text.')

if __name__=='__main__':main()
