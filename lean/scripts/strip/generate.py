"""Generate the finite profile certificate as Lean source.
The Lean checker reconstructs all possible moves from the net definitions.
"""
import runpy,sys
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parent
src=runpy.run_path(str(base/'check.py'))
allowed=src['narrow']()
root=Path('.')  # Replaced in main by a fresh temporary directory.
def orientations():
    for t in src['reps']:
        for a,b,c in product([0,1],repeat=3):
            f=[(y,x) if c else (x,y) for x,y in t]
            yield [(-x if a else x,-y if b else y) for x,y in f]
def generate(x):
    choices=[]
    for f in orientations():
        for a,b in f:
            t=[(x+i-a,j-b) for i,j in f]
            if all(0<=u<6 and x<=u+6*v for u,v in t):
                m=sum(1<<(u+6*v-x) for u,v in t)
                if m not in choices: choices.append(m)
    assert sorted(choices)==sorted(allowed[x])
    return choices
M=[generate(i) for i in range(6)]
def leanfile(name,lines):
    (root/(name+'.lean')).write_bytes(('\n'.join(lines)+'\n').encode('utf-8'))

def menus():
    s=['import Strip6.Orient','','namespace Strip6','',
       '/-! Short lists of legal masks, checked against the eleven input shapes. -/','']
    for i,A in enumerate(M):
        s+=['private def col'+str(i)+' : List ℕ := [']
        for j in range(0,len(A),8):
            s+=['  '+', '.join(map(str,A[j:j+8]))+(',' if j+8<len(A) else ' ]')]
        s+=['','set_option maxHeartbeats 1500000 in',
            f'private lemma gen{i} : generated {i} = col{i} := by decide +kernel','']
    s+=['def candidates : ℕ → List ℕ']+[f'  | {i} => col{i}' for i in range(6)]+[
        '  | _ => []','','theorem candidates_eq (x : ℕ) (hx : x < 6) : generated x = candidates x := by',
        '  have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega',
        '  rcases this with rfl | rfl | rfl | rfl | rfl | rfl']+[
        f'  · exact gen{i}' for i in range(6)]+['',
        'theorem not_gap (x : ℕ) (hx : x < 6) : 1 ∉ candidates x := by',
        '  have h : ∀ i : Fin 6, 1 ∉ candidates i.val := by decide +kernel',
        '  exact h ⟨x,hx⟩','','end Strip6']
    leanfile('Candidates',s)

def lexorder(v):
    x,f,h=v
    return h,x,f.bit_count(),f
def tabulate():
    P=src['compute'](M)
    counts,edges=src['verify'](M,P)
    keys=sorted(P,key=lexorder)
    assert keys[0]==(0,0,0)
    index={v:i for i,v in enumerate(keys)}
    assert len(P)==38264 and edges==81275
    records=[];links=[]
    for v in keys:
        x,f,h=v
        entry=(f<<12)|(h<<9)|(x<<6)|P[v]
        assert entry<1<<37
        records.append(entry)
        kids=[]
        for m in src['options'](v,M):
            assert (m==1 or m in M[x]) and not f&m
            g=f|m
            jump=((g+1)&-(g+1)).bit_length()-1
            w,d=src['step_front'](*v,m)
            assert P[v]&(((P[w]|(P[w]<<6))>>d))==P[v]
            assert not (w[0]==w[1]==0 and P[w]&1)
            assert 0<jump<32 and index[w]<65536
            assert g&(2**jump-1)==2**jump-1 and not (g>>jump&1)
            kids.append((index[w]<<5)|jump)
        links.append(kids)
    print('states',len(P),'edges',sum(map(len,links)),'max arity',max(map(len,links)))
    return records,links

def arrange(records,bits=6):
    def tree(depth,r,stride):
        if not depth:
            z=sum(v<<(37*j) for j,v in enumerate(records[r::stride]))
            return '(.leaf '+hex(z)+')'
        return '(.node '+tree(depth-1,r,2*stride)+'\n  '+tree(depth-1,r+stride,2*stride)+')'
    s=['import Strip6.Kernel','','namespace Strip6','',
       '/-! Every row stores six possible row residues, the column, gaps used and a mask.',
       'The address bits select one of 64 interleaved data words. -/','',
       'def storage : Storage :=','  '+tree(bits,0,1),'',
       'def table (i : ℕ) : Row := decode (fetch storage i)','',
       'theorem first_row : table 0 = ⟨0,0,0,1⟩ := by decide +kernel','',
       'end Strip6']
    leanfile('Records',s)

def encode(groups):
    z=0
    for links in reversed(groups):
        for word in reversed(links):z=(z<<21)|word
        z=(z<<6)|len(links)
    return hex(z)

def combine(labels):
    if len(labels)==1:return labels[0]
    mid=len(labels)//2
    return '(ValidFor.combine '+combine(labels[:mid])+' '+combine(labels[mid:])+')'

def sections(links,per=1536,size=128):
    n=len(links)
    names=[]
    for num,start in enumerate(range(0,n,per)):
        end=min(start+per,n)
        name='Section'+str(num).zfill(2)
        names.append(name)
        s=['import Strip6.Records','','namespace Strip6','',
            f'/-! Closure and nontermination for rows {start} through {end-1} inclusive. -/','']
        rows=[]
        for b in range(start,end,size):
            part=links[b:min(end,b+size)]
            rows.append('checked'+str(b))
            s+=['set_option maxHeartbeats 6000000 in',
                f'private theorem checked{b} : ValidFor table {n} {b} {len(part)} := by',
                f'  apply chunk_sound {encode(part)}',
                '  decide +kernel','']
        s+=[f'theorem span{num} : ValidFor table {n} {start} {end-start} :=',
            '  '+combine(rows),'','end Strip6']
        leanfile(name,s)
    s=[f'import Strip6.{a}' for a in names]+['','namespace Strip6','',
         f'theorem all_rows : ValidFor table {n} 0 {n} :=',
         '  '+combine(['span'+str(i) for i in range(len(names))]),'','end Strip6']
    leanfile('AllRows',s)
    return names
if __name__=='__main__':
    if not __debug__:sys.exit('Enable Python assertions.')
    with TemporaryDirectory(prefix='rebuild-strip6-') as folder:
        root=Path(folder)
        menus()
        rs,kids=tabulate()
        arrange(rs)
        names=sections(kids)
        for name in ['Candidates','Records',*names,'AllRows']:
            path=name+'.lean'
            assert (root/path).read_bytes()==(base.parents[1]/'Strip6'/path).read_bytes(),path
        print('PASS',len(names)+3,'generated files match byte for byte')
