"""Convert profile tables to Lean's proof language. The output needs no trust in this translation."""
from pathlib import Path
import math,sys,os,gzip,collections,itertools,time
from math import comb
from itertools import accumulate
def perfiles(s,r):
    def rec(k,t,p,m):
        if k==len(s):
            if t==0: yield p
            return
        b=s[k]
        for j in range(max(t-m+b,0),min(t,b)+1):
            yield from rec(k+1,t-j,p+(j,),m-b)
    return list(rec(0,r,(),sum(s)))
def digits(x):
    return sum(int(a)<<(6*i)for i,a in enumerate(x))
def packed(s,p):
    c=0;a=b=0
    for z,bg in zip(p,s):
        if bg==2:
            a|=(c+(z==2))<<b
            b+=6
        c+=z;a|=c<<b;b+=6
    v=digits(y for x,t in zip(p,s) for y in ([int(x==1),0] if t==2 else [0]))
    return a,a+v
def before(p,q,mask):
    return all((y+mask-x)&mask==mask for x,y in zip(q,p))
def decode(s,C):
    return tuple(sum(a<=i<b for i in C)for a,b in zip([0]+s,s))
def bits(t,n):return [t>>(6*i)&63 for i in range(n)]
class Plan:
    def __init__(self,id,source=None):
        self.id=id
        self.r=r=int(id[-1]);self.op=op={'bb':0,'bab':1,'baa':2,'menor':3}[id[:-1]]
        file=Path(source)
        self.rows=rows=[]
        with gzip.open(file,'rt')as f:
            self.D,self.bonus,witness,*s=map(int,f.readline().split())
            self.n=n=sum(s)
            self.s=s;ends=list(accumulate(s));self.mask=mask=digits(int(i+1 in ends)for i in range(n))
            V=perfiles(s,r)
            self.N=N=len(V);self.words=P=[packed(s,v)for v in V]
            order=sorted(range(N),key=lambda j:P[j][0]& (mask*63))
            self.order=order
            self.rank=[0]*N
            for j,i in enumerate(order):self.rank[i]=j
            self.tags=[p[0]&(mask*63)for p in P]
            assert len(set(self.tags))==N and all(a<=b<2**192 for a,b in P)
            self.weight=W=[1<<(b-a).bit_count()for a,b in P]
            self.inside=A=[bool(v[0]+v[1]) for v in V]
            self.B=B=comb(n,r)-comb(n-2,r)
            self.cap=B-self.bonus
            self.guard=guard=digits([32]*n)
            deadline=digits(range(1,n+1))+guard
            self.zeros=zeros=[(deadline-3*q)&guard==guard for p,q in P]
            self.wit=i0=witness
            assert not zeros[i0] and not A[i0]
            x=V.index(decode(ends,range(3,3+r)))if op<3 else None
            y=V.index(decode(ends,{3,*range(6,14)} if r==9 else range(5,5+r)))if op<3 else None
            self.ban=ban=[x,y,None,None][op]
            assert sum(W)==comb(n,r)
            need=[self.D*t for t in W];cost=0
            self.extra=0
            # all rows (coefficient, target index, tuple of target splits + leaf descriptions)
            # leaf code 0 = order, 1 or 2 = double target or partner, 3 = triple, 4 = impossible
            for line in f:
                h,i,*rest=map(int,line.split())
                if i!=-1:
                    if len(rest)==2:
                        j,k=rest;need[k]-=h;need[j]-=h;cost+=2*h
                        rows.append((h,i,(3,j,k)))
                    else:
                        j,=rest
                        if A[i]==A[j]:
                            if A[i]:i,j=j,i
                            need[j]+=h
                            rows.append((h,i,(0,j)))
                        else:
                            a,b=P[i];c,d=P[j]
                            code=1 if (deadline-2*a-d)&guard==guard and (deadline-2*b-c)&guard==guard else 2
                            if code==2:assert (deadline-a-2*d)&guard==guard and (deadline-b-2*c)&guard==guard,(i,j)
                            need[j]-=h;cost+=h;rows.append((h,i,(code,j)))
                    need[i]-=h
                else:
                    i,p,*code=rest
                    total=h<<p
                    need[i]-=total
                    t=total
                    instr=[]
                    for step in range(p+1):
                        if step<p:
                            pos,w=code[2*step:2*step+2]
                            start=ends[pos]-2
                            t//=2
                        else:w=code[-1]
                        if w==1:b=(4,)
                        elif w<0:
                            j=-w-1;need[j]-=t;cost+=t;b=(1,j)
                        else:
                            j=w-2 if w else i;need[j]+=t;b=(0,j)
                        if step<p:instr.extend((5,start,b))
                        else:instr.append(b)
                    it=instr.pop()
                    while instr:
                        b=instr.pop();start=instr.pop();it=(instr.pop(),start,b,it)
                    rows.append((total,i,it))
            for i,z in enumerate(need):
                if A[i] and z<0:
                    if op not in (1,2) or not before(P[i],P[i0],guard):continue
                    rows.append((-z,i0,(0,i)));need[i0]+=z;need[i]=0;self.extra+=1
                elif not A[i] and z>0 and i!=ban and i!=i0 and not zeros[i]:
                    if ban is None or not before(P[ban],P[i],guard):continue
                    rows.append((z,i,(0,ban)));need[ban]+=z;need[i]=0;self.extra+=1
            self.R=R=-need[i0];need[i0]=0
            self.C=C=max(0,need[ban]) if ban is not None else 0
            if ban is not None:need[ban]-=C
            self.charge=charge=[0 if zero else max(0,t)for t,zero in zip(need,zeros)]
            self.total=cost
            assert R>=self.D*self.bonus+1
            assert sum(charge)+cost<R+self.D*self.cap,(self.id,R,C,sum(charge),cost,R+self.D*self.cap)
            print(id,n,r,N,len(rows),'extra',self.extra,'reward',R,'abs',C,'slack',R+self.D*self.cap-cost-sum(charge),flush=True)

import math,re
hdr="""open Finset Erdos1020Proof Three
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option Elab.async false
set_option exponentiation.threshold 16384
"""
def paths(l,h,i=0,d=1):
    if h-l==1:yield i
    else:
        z=(l+h)//2;yield from paths(l,z,i,d*2);yield from paths(z,h,i+d,d*2)
def addresses(P):
    x=list(paths(0,P.N));return [x[v]for v in P.rank]
def join(lst,fn='.fork'):
    if len(lst)==1:return lst[0]
    m=len(lst)//2
    return '('+fn+' '+join(lst[:m],fn)+' '+join(lst[m:],fn)+')'
def chain(P,code,h):
    t=code[0];ad=P.ad
    if t==5:
        _,j,c,d=code
        return f'(.cut {j} {chain(P,c,h//2)} {stmt(P,d,h//2)})'
    if t==4:return '.zero'
    u=code[1]
    if t==0:
        P.w[u]+=h
        return f'(.ord {ad[u]})'
    P.v[u]+=h;P.cost+=h
    if t<3:return f'(.two {t-1} {ad[u]})'
    k=code[2];P.v[k]+=h;P.cost+=h
    return f'(.three {ad[u]} {ad[k]})'
def stmt(P,w,h):
    x=chain(P,w,h)
    if w[0]==5:return x
    return '(.last '+x+')'
def setstart(P):
    P.ad=addresses(P);P.cost=0
    P.v=[0]*P.N;P.w=[0]*P.N
    P.w[P.wit]=P.R
    if P.ban is not None:P.v[P.ban]=P.C
def row(P,b):
    h,i,w=b;P.v[i]+=h
    return f'⟨{h},{P.ad[i]},{stmt(P,w,h)}⟩'
def cell(P,i):
    a,b=P.words[i];return f'⟨{a},{b}⟩'

def blocks(l,h,d):
    if d:
        m=(l+h)//2
        yield from blocks(l,m,d-1)
        yield from blocks(m,h,d-1)
    else:yield l,h
def height(n,lim):
    return max(0,((n+lim-1)//lim-1).bit_length())
def write(name,deps,ns,body):
    p=root/(name+'.lean')
    content=''.join('import '+x+'\n' for x in deps)+hdr+'\nnamespace Three.'+ns+'\n'+'\n'.join(body)+'\nend Three.'+ns+'\n'
    if not p.exists() or p.read_text()!=content:p.write_text(content)
    return name
def defn(n,typ,b):return 'noncomputable def '+n+' : '+typ+' := '+b
def decl(P):
    S=P.key
    base=f'{P.n} {P.r} {P.mask}'
    P.sub=list(blocks(0,P.N,height(P.N,2340)))
    P.cap=height(P.N,124)-height(P.N,2340) if P.N>124 else 0
    P.depth=height(P.N,21)-P.cap-height(P.N,2340)
    P.pieces={};P.which=[0]*P.N;P.outer={};P.bounds={}
    names=[];pfs=[];modules=[];P.anchors=[]
    for i,(l,h)in enumerate(P.sub):
        a1=[];b1=[];out=[]
        for a,b in blocks(l,h,P.cap):
            cum=[]
            P.bounds[a]=b;P.which[a:b]=[a]*(b-a);P.outer[a]=i
            P.pieces[a]=list(blocks(a,b,P.depth))
            for e,f in P.pieces[a]:
                packed=sum((p+(q<<192))<<(384*k)for k,(p,q)in enumerate(P.words[v]for v in P.order[e:f]))
                out.append(f'def p{e} : ℕ := {hex(packed)}')
                cum.append(f'(address {f-e} p{e} 0)')
            name=f'a{a}';a1.append(name);b1.append(f'v{a}')
            out.append(defn(name,'Sheet',join(cum)))
            out.append(f'lemma v{a} : ready {base} {name} = true := initial_sound (by rfl) (by decide +kernel)')
        name=f'u{i}';names.append(name);pfs.append('h'+name);P.anchors.append(a1)
        out.append(defn(name,'Sheet',join(a1)))
        out.append(f'lemma h{name} : ready {base} {name} = true := '+join(b1,'readyPair'))
        modules.append(write(S+'Part'+str(i),['Extracto'],S,out))
    out=[defn('master','Sheet',join(names)),f'lemma ok : ready {base} master = true := '+join(pfs,'readyPair'),'#print axioms ok']
    write(S+'Start',modules,S,out)
    print(P.r,P.N,P.mask,len(P.sub),P.cap,P.depth,flush=True)
def affected(w):
    t=w[0]
    if t==5:return affected(w[2])+affected(w[3])
    return () if t==4 else w[1:]
def run(P,lim=264,per=5,early=0):
    n,r,m,R,D,cap=P.n,P.r,P.mask,P.R,P.D,P.cap0
    S=P.key;op=(P.key if r<8 else '')+P.id.capitalize()
    ns=S+'.'+op
    b=P.ban if P.ban is not None else P.wit
    def output(label,args,text):return write(op+label,args,ns,text)
    subnames={a:f'a{a}'for a in P.bounds}
    roots=[f'u{i}'for i in range(len(P.sub))]
    state='start'
    def update(t,touched,out):
        ds={P.which[P.rank[i]]for i in touched}
        for a in sorted(ds):
            parts=[]
            for e,f in P.pieces[a]:
                z=sum((P.v[j]+(P.w[j]<<56))<<(112*k)for k,j in enumerate(P.order[e:f]))
                parts.append(f'(address {f-e} p{e} {hex(z)})')
            name=f'c{a}_{t}'
            out.append(defn(name,'Sheet',join(parts)));subnames[a]=name
        for i in sorted({P.outer[a]for a in ds}):
            l,h=P.sub[i];name=f'k{i}_{t}'
            out.append(defn(name,'Sheet',join([subnames[a] for a,b in blocks(l,h,P.cap)])))
            roots[i]=name
        name='s'+str(t)
        out.append(defn(name,'State',f'⟨{join(roots)},{P.cost}⟩'))
        return name
    def key(l):
        x,a,w=l
        c=tuple(P.rank[i]for i in (a,)+affected(w))
        return (0 if w[0]==0 else 1,min(c)//150,max(c)//150,c)
    P.rows.sort(key=key)
    tail=[f'theorem solve {{F : Family {n}}} (G : Game F {r})',
        f'    (full : score F {cell(P,P.wit)} = 2^{n})',
        *([f'    (empty : score F {cell(P,b)} = 0)']if P.C else []),
        f'    : F.card < {cap} := by',
        f'  have h0 : Bounded F {r} {m} {R} start := by',
        f'    apply beginProof ok',
        f'    · exact full',
        '    · '+('exact Or.inr empty' if P.C else 'exact Or.inl rfl')]
    records=[];seq=0
    head=[defn('start','State',f'seed master {P.ad[P.wit]} {R} {P.ad[b]} {P.C}')]
    parent=output('Seed',[S+'Start'],head)
    for batch,s0 in enumerate(range(0,len(P.rows),lim*per),1):
        defs=[];proof=[];prev=state;steps=[]
        if batch==1:
            state=update(0,[P.wit,b],defs)
            proof.append(f'lemma begin0 : start = {state} := by rfl')
        for count,i in enumerate(range(s0,min(s0+lim*per,len(P.rows)),lim),1):
            seq+=1
            q=P.rows[i:i+lim]
            expr=',\n  '.join(row(P,w)for w in q)
            dest=update(seq,{j for (_,a,code) in q for j in (a,)+affected(code)},defs)
            rl=f'b{seq}'
            proof.extend([defn(rl,'List Row','[\n  '+expr+']'),f'lemma step{seq} : runRows {n} {rl} {state} = some {dest} := by rfl'])
            steps.append(f'  have h{count} := runRows_sound (by decide) (by decide) G h{count-1} {rl} step{seq}')
            state=dest
        parent=output('Ledger'+str(batch),[parent],defs)
        proof.extend([f'theorem walk{batch} {{F : Family {n}}} (G : Game F {r})',
                      f'    (h0 : Bounded F {r} {m} {R} {prev}) : Bounded F {r} {m} {R} {state} := by',
                      *(['  rw [begin0] at h0'] if batch==1 else []),*steps,'  exact h'+str(count)])
        # For the long final branches use the closed-equality tactic. This is
        # only a speed-up: remove it for ordinary reflexivity elaboration.
        kernel=(r<8 or r==9 and batch>{'Bb9':70,'Bab9':65}.get(op,0))
        if kernel:
            proof=[s.replace(':= by rfl',':= by kernel_rfl') for s in proof]
        records.append(output('Walk'+str(batch),[parent]+(['KernelRfl'] if kernel else []),proof))
        tail.append(f'  have h{batch} := walk{batch} G h{batch-1}')
        if batch==early:return
    assert P.cost==P.total and max(max(P.v),max(P.w))<2**56
    charge=[0 if z else max(0,D*t+y-x) for z,t,x,y in zip(P.zeros,P.weight,P.v,P.w)]
    assert charge==P.charge,(sum(charge),sum(P.charge),[(i,a,b)for i,(a,b)in enumerate(zip(charge,P.charge))if a!=b][:3])
    def rep(l,h):
        w=sum(P.weight[j]for j in P.order[l:h]);u=sum(charge[j]for j in P.order[l:h])
        return f'⟨true,{P.tags[P.order[l]]},{P.tags[P.order[h-1]]},{w},{u}⟩'
    tops=[]
    for i,(l,h)in enumerate(P.sub):
        body=[];t=[]
        for a,bx in blocks(l,h,P.cap):
            name=f'done{a}';t.append(name)
            body.append(f'lemma {name} : report {n} {m} {D} {subnames[a]} = {rep(a,bx)} := by rfl')
        name=f'top{i}';tops.append(name)
        body.append(f'lemma {name} : report {n} {m} {D} {roots[i]} = {rep(l,h)} := '+join(t,'combine'))
        records.append(output(f'Exit{i}',[parent],body))
    tail.insert(0,f'lemma tally : report {n} {m} {D} {state}.t = {rep(0,P.N)} := '+join(tops,'combine'))
    tail.extend([f'  exact closeReport G h{batch} (by decide) (by decide) (by rfl) tally (by rfl)','#print axioms solve'])
    output('Close',records,tail)
    print(P.id,'walks',batch,'ledgers',seq,'leaves',len(P.rows),'credit limit',max(max(P.v),max(P.w)),flush=True)

def generate(path):
    match=re.fullmatch(r'(?:t(\d+)_)?(\w+)\.txt.gz',path.name)
    n,id=match.groups()
    P=Plan(id,path)
    if n:
        P.key='Lo'+str(n)+('_fine' if all(b==1 for b in P.s)else '')
        assert P.n==int(n)
    else:
        P.key=f'Grid{P.r}'
    setstart(P)
    P.mask*=63
    P.cap0=P.cap
    decl(P)
    run(P)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled.')
    root=Path(sys.argv[1])
    root.mkdir(exist_ok=True,parents=True)
    inputs=sorted((Path(__file__).parent/'certificates').glob('*.txt.gz'))
    for path in inputs:
        if len(sys.argv)>2 and not any(path.name.startswith(a)for a in sys.argv[2:]):continue
        generate(path)
