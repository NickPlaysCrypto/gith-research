"""Build a fresh compressed A234504 proof with Lean and Mathlib 4.33.1 on LEAN_PATH."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, hashlib, os, re, shutil, subprocess
from generate import leaf, rangeproof
ROOT=Path(__file__).resolve().parent
def verify(ok,what):
    if not ok: raise ValueError(what)
def compile_module(name,probe=True):
    result=subprocess.run([lean,'-s','131072','-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],capture_output=True,text=True)
    msg=result.stdout+result.stderr
    Path(name+'.log').write_text(msg)
    verify(not result.returncode and 'sorryAx' not in msg and 'error:' not in msg,(name,msg[:450]))
    if probe:
        ax=re.findall(r"depends on axioms: \[(.*?)\]",msg)
        verify(ax or 'does not depend on any axioms' in msg,'missing axiom probe in '+name)
        for a in ax:verify(set(a.split(', '))<={'propext','Classical.choice','Quot.sound'},a)
    if name in ('Cover','NewFinal','CheckOMA'):print(msg.strip(),flush=True)
def make_witness(e):
    res=subprocess.run(['./stage',str(e),'4096'],capture_output=True,text=True,check=True)
    name='W'+str(e)
    Path(name+'.lean').write_text(leaf(e,res.stdout))
    compile_module(name)
def batch(action,items):
    with ThreadPoolExecutor(args.jobs) as pool:
        for j,_ in enumerate(pool.map(action,items),1):
            if j%100==0 or j==len(items): print(j,'of',len(items),'finished',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True,help='Fresh directory')
    p.add_argument('--lean',default='lean')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--full',action='store_true')
    p.add_argument('--statement',type=Path,help='Original statements/oeis-a234504.lean, for the optional OMA wrapper')
    args=p.parse_args()
    lean=shutil.which(args.lean)
    verify(lean and args.jobs>=1,'Lean and at least one worker required')
    if args.statement:
        st=args.statement.read_bytes()
        verify(hashlib.sha1(b'blob '+str(len(st)).encode()+b'\0'+st).hexdigest()=='b46dcf3d198154580e1affa955ce3db57ad8848d','unexpected target')
    lp=[os.path.abspath(path) for path in os.environ.get('LEAN_PATH','').split(os.pathsep) if path]
    args.output.mkdir(parents=True,exist_ok=False)
    os.chdir(args.output)
    os.environ['LEAN_PATH']=os.pathsep.join([os.getcwd(),*lp])
    for s in ROOT.glob('*.lean'):shutil.copyfile(s,s.name)
    flags=['-I/opt/homebrew/include','-L/opt/homebrew/lib'] if Path('/opt/homebrew/include/gmp.h').exists() else []
    subprocess.run(['cc','-O3',str(ROOT/'stage.c'),*flags,'-lgmp','-o','stage'],check=True)
    blocks=sorted(f.stem for f in Path('.').glob('Rest*.lean'))
    nums=sorted(int(l[8:]) for b in blocks for l in Path(b+'.lean').read_text().splitlines() if l.startswith('import W'))
    verify(len(set(nums))==len(nums)==6975 and sum(nums)==733276618,'unexpected list')
    for stem in ['Kernel','Count','Bitmap']:compile_module(stem,False)
    for stem in ['Power','Factor','Cover','CycleBlock']:compile_module(stem)
    if not args.full:
        Path('Sample.lean').write_text(rangeproof(1,17))
        compile_module('Sample')
        make_witness(nums[0])
        print('Smoke test passed, including the divisor cover and all 53 short cycles, 16 splits and one Fermat witness.')
    else:
        batch(compile_module,sorted(s.stem for s in Path('.').glob('R[0-9]*.lean')))
        compile_module('Coverage')
        batch(make_witness,nums[::-1])
        batch(compile_module,blocks)
        compile_module('NewFinal')
        if args.statement:
            Path('OMAStatements').mkdir()
            src=Path('OMAStatements/S_oeis_a234504.lean')
            src.write_bytes(st)
            subprocess.run([lean,'-o',str(src.with_suffix('.olean')),str(src)],check=True)
            compile_module('CheckOMA')
        h=hashlib.sha256()
        for f in sorted(Path('.').glob('*.lean')):
            h.update((hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n').encode())
        verify(h.hexdigest()==(ROOT/'proof.sha256').read_text().strip(),'source mismatch')
        print('Full local replay passed. Exact wrapper checked:',bool(args.statement))
