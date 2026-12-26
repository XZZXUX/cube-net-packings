"""Check the 6 by 6k cube-net packing conjecture for all positive integers k. Python 3.10+."""
from itertools import product
from collections import Counter,deque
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

def narrow(w=6):
    aimed=[[] for i in range(w)]
    for p in shapes:
        x0=min(x for x,y in p if not y)
        for dx in range(w-max(x for x,y in p)):
            m=sum(1<<(x-x0+w*y) for x,y in p)
            aimed[x0+dx].append(m)
    return aimed

def step_front(x,f,h,t):
    # t is 1 for a unit gap, otherwise the six bits of a legal net.
    assert f&1==0 and t&1 and (f&t)==0
    g=f|t
    l=((g+1)&-(g+1)).bit_length()-1
    assert 1<=l<=26 and g%(1<<l)==(1<<l)-1
    return ((x+l)%6,g>>l,h+(t==1)), (x+l)//6

def phase_advance(bits,d):
    return ((bits<<d)&63)|(bits>>(6-d))

def options(key,allowed):
    x,f,h=key
    if h<6: yield 1
    for t in allowed[x]:
        if not f&t:yield t

def compute(allowed):
    # Bit r of the value means that the row at the first unfilled cell
    # may be congruent to r modulo 6.
    entry=(0,0,0)
    phases={entry:1}
    q=deque([entry])
    todo={entry}
    while q:
        v=q.popleft()
        todo.remove(v)
        ph=phases[v]
        for t in options(v,allowed):
            w,turn=step_front(*v,t)
            bits=phase_advance(ph,turn)
            old=phases.get(w,0)
            if bits&~old:
                phases[w]=old|bits
                if w not in todo:
                    q.append(w)
                    todo.add(w)
    return phases

def verify(allowed,phases):
    assert phases[0,0,0]&1
    counts=Counter()
    total=0
    for (x,f,h),ph in phases.items():
        assert 0<=x<6 and 0<=h<=6 and 0<=f<(1<<25) and not f&1 and 0<ph<64
        counts[h]+=1
        for t in options((x,f,h),allowed):
            total+=1
            (a,b,c),turn=step_front(x,f,h,t)
            for r in range(6):
                if ph>>r&1:
                    z=(r+turn)%6
                    assert phases[a,b,c]>>z&1
                    assert not (a==b==z==0), 'a move can end at a clean height divisible by six'
    return counts,total

def upper(n):
    # Two strips of width three. Consecutive copies in each strip are two rows apart.
    stair=((0,0),(0,1),(1,1),(1,2),(2,2),(2,3))
    assert stair in shapes
    return [tuple((3*i+x,2*j+y) for x,y in stair)
            for i in range(2) for j in range(3*n-1)]

def main():
    if not __debug__:sys.exit('Enable Python assertions.')
    allowed=narrow()
    assert [len(l) for l in allowed]==[20,44,58,54,38,10]
    print('Nets up to reflection and rotation',len(reps),'fixed orientations',len(shapes))
    print('Legal net masks per column',list(map(len,allowed)))
    phases=compute(allowed)
    counts,edges=verify(allowed,phases)
    print('State counts for holes 0 through 6',[counts[i] for i in range(7)])
    print('States',len(phases),'transitions',edges)
    print('Return to empty profile after a positive number of rows divisible by six: impossible.')
    print('Admissible row residues for the empty profile with six gaps',
          [r for r in range(6) if phases[0,0,6]>>r&1])
    for n in [1,2,3,4,10,100,1000]:
        tiles=upper(n)
        s={p for t in tiles for p in t}
        assert len(s)==6*len(tiles)==36*n-12
        assert all(0<=x<6 and 0<=y<6*n for x,y in s)
    print('Checked staircase construction on seven sample heights.')
    print('PASS transitions closed, terminal excluded')

if __name__=='__main__':main()
