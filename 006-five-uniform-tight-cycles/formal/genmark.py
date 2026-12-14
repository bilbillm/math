from itertools import combinations
from pathlib import Path

P=list(combinations(range(5),2))
def generate(g):
    edges=[i for i in range(10)if g>>i&1]
    for m in range(1,32):
        if m.bit_count()<=2 and all((m>>P[i][0])%2==(m>>P[i][1])%2 for i in edges):
            return ('viaCut',m)
    for tree in combinations(edges,4):
        rho=list(range(5))
        for a in tree:
            i,j=P[a]
            rho=[i if v==j else j if v==i else v for v in rho]
        q=[0]
        for i in range(4):q.append(rho.index(q[-1]))
        if len(set(q))==5:
            return ('viaTree',*tree,sum(x<<(3*j)for j,x in enumerate(q)))
    raise AssertionError(g)

def gen():
    text=['import FiveTrees','namespace TightTuran.Five',
          'set_option maxHeartbeats 32000000','set_option maxRecDepth 8192','']
    prev='noVerdictNeeded'
    totals=[0,0]
    for a in range(0,1024,16):
        nm='verdict'+str(a+16)
        text+=['theorem '+nm+' : ∀ g, g < '+str(a+16)+' → Verdict g :=']
        for i in range(a,a+16):
            ty,*q=generate(i);totals[ty=='viaTree']+=1
            text+=['  '+('(' if i>a else '')+'extendVerdict']
        text+=['    '+prev]
        for i in range(a,a+16):
            ty,*q=generate(i)
            text+=['    ('+ty+' '+str(i)+' '+' '.join(map(str,q))+' (by decide +kernel))'+(')'if i<a+15 else '')]
        text+=['']
        prev=nm
    text+=[
      'theorem exists_mark {V : Type} {H : Host V} {x : Window V} (hs : Symmetric H)',
      '    {L : Nat} (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (avoid : ¬Closed H L) :',
      '    ∃ f, Mark H x f := mark_of_verdict verdict1024 hs hl h5 avoid',
      '#print axioms exists_mark','end TightTuran.Five']
    Path('FiveMark.lean').write_text('\n'.join(text)+'\n')
    print('masks with a small component / spanning tree:',*totals)
if __name__=='__main__':gen()
