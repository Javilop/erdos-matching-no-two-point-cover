#!/usr/bin/env python3
"""Replay the 34 integer certificates without Lean or an LP solver.

The profile averages in this checker are rational variables in [0,1].
The recorded inequalities are added only after the prefix tests succeed.
All final margins are checked in integers. Python 3.11 or later.
"""
from pathlib import Path
from math import comb
from hashlib import sha256
from itertools import accumulate
from collections import Counter
import gzip, argparse, re, concurrent.futures

ROOT = Path(__file__).resolve().parent
CASES = {(2,7):10, (2,8):10, (3,10):60, (3,11):70, (3,12):80,
         (4,13):365, (4,14):455, (4,15):566, (5,16):2256, (5,17):2975,
         (6,19):14294, (7,22):91308, (8,25):584826, (9,28):3758040}

def require(b, label):
    if not b:
        raise ValueError(f'Certificate check failed at {label}')

def cases():
    for (r,n),bound in CASES.items():
        modes = ['menor'] if n <= 10 else ['bb','baa'] if r == 3 else ['bb','bab','baa']
        for op in modes:
            prefix = f't{n}_' if r < 8 else ''
            yield (r,n,bound,op,ROOT/'certificates'/f'{prefix}{op}{r}.txt.gz')

def profiles(s,r):
    def rec(j,t,p,m):
        if j==len(s):
            if t==0:
                yield p
            return
        a=s[j]
        for x in range(max(t-m+a,0),min(t,a)+1):
            yield from rec(j+1,t-x,p+(x,),m-a)
    return list(rec(0,r,(),sum(s)))

def earlier(u,v):
    # Every block endpoint has at least as many entries in u.
    return all(x>=y for x,y in zip(accumulate(u),accumulate(v)))

def allowed(s,u,v,fixed,kind):
    # Check every prefix, including prefixes strictly inside a block.
    # A partial two-block has two equiprobable orientations. For case S
    # couple by the same orientation. For P use opposite orientations.
    # Conditional coordinates of u leave v unbiased.
    slack=0
    for j,(b,x,y) in enumerate(zip(s,u,v)):
        if kind=='T':
            end=b-3*x
            middle=1-3*fixed.get(j,min(x,1))
        elif kind=='P':
            end=b-2*x-y
            other=min(y,1) if j in fixed or x!=1 else int(y==b)
            middle=1-2*fixed.get(j,min(x,1))-other
        elif kind=='S':
            end=y-x
            middle=(int(y==b)-fixed[j]) if j in fixed else min(0,end)
        else:
            raise ValueError(kind)
        if b==2 and slack+middle<0:
            return False
        slack+=end
        if slack<0:
            return False
    return True

def check(args,alter=''):
    r,n,bound,op,path=args
    with gzip.open(path,'rt',encoding='ascii') as f:
        D,bonus,witness,*s=map(int,f.readline().split())
        B=comb(n,r)-comb(n-2,r)
        require(n>=3*r+1 and D>0 and s[:2]==[1,1] and sum(s)==n and set(s)<={1,2},'blocks')
        require(bonus==B-bound-1 and bonus>=0,'target')
        V=profiles(s,r)
        W=[1<<sum(b==2 and t==1 for b,t in zip(s,u)) for u in V]
        S=[1 if u[0]+u[1] else -1 for u in V]
        require(sum(W)==comb(n,r),'full layer')
        require(sum(w for w,sign in zip(W,S) if sign>0)==B,'two-star count')
        C=[D*w*sign for w,sign in zip(W,S)]
        def profile(points):
            out=[]; pos=0
            for b in s:
                out.append(sum(i in points for i in range(pos,pos+b)))
                pos+=b
            return tuple(out)
        E=set(range(2,r+2))
        u=profile(E)
        if W[V.index(u)]!=1:
            require(W[V.index(u)]==2 and u==profile(E-{r+1}|{r+2}),'two forced exteriors')
        X=profile(set(range(3,r+3)))
        Y=profile({3,*range(6,14)} if r==9 else set(range(5,5+r)))
        if r==3: Y=X
        if op!='menor':
            require(W[V.index(X)]==1 and W[V.index(Y)]==1,'branch sets')
            require(earlier(X,Y),'nested branch')
        present={'bb':None,'bab':X,'baa':Y,'menor':None}[op]
        absent={'bb':X,'bab':Y,'baa':None,'menor':None}[op]
        w=V.index(present or u)
        require(w==witness and S[w]<0,'witness')
        C[w]-=D*bonus
        def valid(i):return 0<=i<len(V)
        cnt=Counter()
        for line,row in enumerate(f,2):
            h,tag,*rest=map(int,row.split())
            if alter=='sign' and line==2:h=-h
            if alter=='index' and line==2:tag=len(V)
            require(h>0,line)
            if tag!=-1:
                require(len(rest) in (1,2) and valid(tag) and all(map(valid,rest)),line)
                i,j=tag,rest[0]
                u,v=V[i],V[j]
                if len(rest)==2:
                    k=rest[1]
                    require(S[i]==-1 and S[j]==S[k]==1,line)
                    require(all(x+y+z<=b for x,y,z,b in zip(u,v,V[k],s)),line)
                    cnt['triple']+=1; C[k]-=h
                elif S[i]==S[j]:
                    require(earlier(u,v) if S[i]>0 else earlier(v,u),line)
                    cnt['order']+=1
                else:
                    require(S[i]==-1 and (allowed(s,u,v,{},'P') or allowed(s,v,u,{},'P')),line)
                    cnt['pair']+=1
                C[i]+=h; C[j]-=h
                continue
            i,p,*code=rest
            require(valid(i) and 0<=p<=r and len(code)==2*p+1,line)
            u=V[i]; fixed={}; weight=1<<p; total=0
            cnt['split']+=1
            for k in range(p+1):
                if k<p:
                    j,b=code[2*k:2*k+2]
                    require(2<=j<len(s) and s[j]==2 and u[j]==1 and j not in fixed,line)
                    fixed[j]=1; weight//=2
                else:
                    b=code[-1]
                total+=weight
                if b==1:
                    require(S[i]<0 and allowed(s,u,u,fixed,'T'),line)
                else:
                    v=-b-1 if b<0 else b-2 if b else i
                    kind='P' if b<0 else 'S'
                    require(valid(v) and ((S[i]==S[v])==(kind=='S')),line)
                    require(allowed(s,u,V[v],fixed,kind),line)
                    C[v]+=h*weight*S[i]
                if k<p:
                    fixed[j]=0
            require(total==1<<p,line)
            C[i]-=h*total*S[i]
    # The witness variable equals one. Fixed zero variables pay nothing.
    # For every other variable charge the whole negative part, if any.
    # This allows rounded rational duals without trusting floating point.
    margin=C[w]
    for j,u in enumerate(V):
        if j==w or C[j]>=0:continue
        if S[j]<0 and allowed(s,u,u,{},'T'):continue
        if S[j]>0 and present is not None and earlier(u,present):continue
        if S[j]<0 and absent is not None and earlier(absent,u):continue
        margin+=C[j]
    require(margin>0,'integer margin')
    return len(V),sum(cnt.values()),margin,D,cnt

def run(args):
    for alteration in ('index','sign'):
        try:
            check(args,alteration)
        except ValueError as ex:
            if str(ex)!='Certificate check failed at 2':raise
        else:
            raise AssertionError('Changed row accepted')
    nprofiles,rows,margin,D,counts=check(args)
    r,n,bound,op,path=args
    return (path.name,nprofiles,rows,margin,D,bound,dict(counts),sha256(path.read_bytes()).hexdigest())

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j','--jobs',type=int,default=1)
    parser.add_argument('--rank',type=int,nargs='+')
    opts=parser.parse_args()
    tasks=list(cases())
    require(len(tasks)==34 and {x[-1] for x in tasks}==set((ROOT/'certificates').glob('*.txt.gz')),'inventory')
    if opts.rank:tasks=[t for t in tasks if t[0] in opts.rank]
    require(tasks and 1<=opts.jobs<=16,'arguments')
    with concurrent.futures.ProcessPoolExecutor(opts.jobs) as executor:
        for record in executor.map(run,tasks):
            print(*record,flush=True)
    print(f'{len(tasks)} certificates passed, {2*len(tasks)} negative controls rejected.')
if __name__=='__main__':main()
