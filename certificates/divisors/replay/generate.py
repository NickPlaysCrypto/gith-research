"""Deterministic source generators. Each arithmetic claim uses the Lean kernel."""

def leaf(e,lit):
 lines=['module','public import Kernel','open Sun','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
 prev='(Run.start (e := '+str(e)+'))'
 n=0
 for i,x in [l.split() for l in lit.splitlines()[1:]]:
  k=int(i)-n
  lines.append(f'private theorem h{i} : Run {e} {i} 0x{x} :=\n  Run.more {k} {prev} (by decide +kernel)')
  prev=f'h{i}'
  n=int(i)
 if n!=e:raise ValueError(e)
 lines.append(f'public theorem Sun.w{e} : Witness {e} :=\n  close h{e} (by decide +kernel)\n#print axioms Sun.w{e}\n')
 return '\n'.join(lines)

def merge(ts,name):
 if len(ts)==1:return ts[0]
 n=len(ts)//2
 return '('+name+' '+merge(ts[:n],name)+' '+merge(ts[n:],name)+')'
def rangeproof(start,end,width=256):
 out=['module','public import Bitmap','namespace Sun','set_option maxHeartbeats 0','set_option maxRecDepth 1000000']
 proofs=[]
 for a in range(start,end,width):
  b=min(end,a+width)
  out.append(f'private theorem p{a} : Range bits {a} {b} := scan_range (i:={b-a}) (by decide +kernel)')
  proofs.append('p'+str(a))
 out.append(f'public theorem range{start} : Range bits {start} {end} :=\n  '+merge(proofs,'join'))
 out+=['#print axioms range'+str(start),'end Sun']
 return '\n'.join(out)+'\n'

