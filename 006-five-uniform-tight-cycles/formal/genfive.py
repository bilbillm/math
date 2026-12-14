from pathlib import Path
import sys
sys.path.insert(0,'certificate')
from certificate5 import *
def matrix(mask):
    return sum((1<<(i*7+j))+(1<<(j*7+i)) for t,(i,j) in enumerate(pairs) if mask>>t&1)

def records():
    for mask in representatives():
        N = [set() for _ in V]
        for t,(u,v) in enumerate(pairs):
            if mask >> t & 1:
                N[u].add(v); N[v].add(u)
        def ok(u,v):
            if v not in N[u]: return True
            def mono(S,A):return S<=A or S.isdisjoint(A)
            for k in (1,2):
                for choice in combinations([i for i in V if i not in (u,v)], k):
                    A=frozenset(choice)
                    if mono(N[u]-{v},A) and mono(N[v]-{u},A):return True
            return False
        bad=[(i,j) for i,j in pairs if not ok(i,j)]
        if bad: yield mask,matrix(mask),bad[0]
        else:
            bad=[(i,j) for i,j in pairs if not list(local_scores(N,i,j))]
            yield mask,matrix(mask),bad[0]if bad else ((7,1) if mask==375777 else (7,0))

def keys(n):
    if n==0:return [0]
    ps=list(combinations(range(n),2))
    ix={e:i for i,e in enumerate(ps)}
    ts=[[1<<ix[tuple(sorted((pi[u],pi[v])))] for u,v in ps]for pi in permutations(range(n))]
    seen=set();reps=[]
    for m in range(1<<len(ps)):
        if m in seen:continue
        hits=[i for i in range(len(ps)) if m>>i&1]
        reps.append(sum(1<<pairs.index(ps[i])for i in hits))
        seen.update(sum(tab[i]for i in hits)for tab in ts)
    assert len(seen)==1<<len(ps)
    return reps

def chains(k,parents,kids):
    needed={m|sum((1<<pairs.index((i,k))) for i in range(k) if b>>i&1):(m,b)
            for m in parents for b in range(1<<k)}
    found={}
    tab=[]
    for p in permutations(range(k+1)):
        bits=[1<<pairs.index(tuple(sorted((p[i],p[j]))))if j<=k else 0 for i,j in pairs]
        code=sum(x<<(3*t) for t,x in enumerate(p))
        tab.append((bits,code))
    for g in kids:
        hit=[i for i in range(21) if g>>i&1]
        for t,code in tab:
            cur=sum(t[i] for i in hit)
            if cur in needed:found[needed.pop(cur)]=(g,code)
    assert not needed
    return found

def name(k,g):
    return 'cover'+str(k)+'_'+str(g)
def decl(k,g,info):
    s='theorem '+name(k,g)+' : Covers '+str(k)+' '+str(matrix(g))+' := '
    if k==7:
        return s+'leaf (hint:='+str(info[g])+') (by decide +kernel)'
    lst=['⟨'+str(matrix(h))+', '+str(p)+', '+name(k+1,h)+'⟩'
         for h,p in [info[g,b]for b in range(1<<k)]]
    return s+'\n  covers_step [\n    '+',\n    '.join(lst)+'] (by decide +kernel)'
def batch(mod,imps,decls,data):
    text=['import '+q for q in imps]+['','namespace TightTuran.Five',
        'set_option maxRecDepth 8192','set_option maxHeartbeats 16000000','']
    text+=decls
    if data:
        text+=['',
          'theorem every_seven_point_graph (f : Relation) (h : Simple f) :',
          '    ∃ g, Represents 7 f g ∧ Good g :=',
          '  cover0_0 f h (zero_rep f)','',
          '#print axioms every_seven_point_graph']
    text+=['end TightTuran.Five']
    Path('formal/'+mod+'.lean').write_text('\n'.join(text)+'\n')
def produce():
    results=list(records())
    mats={7:[m for m,g,h in results]}
    mats.update({k:keys(k)for k in range(7)})
    assert [len(mats[k])for k in range(8)]==[1,1,2,4,11,34,156,1044]
    print('representative counts:',[len(mats[k])for k in range(8)],flush=True)
    order=[];imps=['FiveAugment']
    for k in range(7,-1,-1):
        info={m:h for m,g,h in results} if k==7 else chains(k,mats[k],mats[k+1])
        step=32 if k==7 else (6 if k==6 else 10)
        nextimp=[]
        for j in range(0,len(mats[k]),step):
            mod='FiveLevel'+str(k)+'Part'+str(j//step)
            nextimp.append(mod);order.append(mod)
            batch(mod,imps,[decl(k,m,info)for m in mats[k][j:j+step]],k==0)
        imps=nextimp
        print(k,len(info),'entries',len(nextimp),'modules',flush=True)
    Path('formal/Five.order').write_text(' '.join(order)+'\n')
if __name__=='__main__':produce()

