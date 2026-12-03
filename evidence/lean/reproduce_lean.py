import os, sys, json, shutil, re, subprocess, hashlib, time
from pathlib import Path
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
W = Path(__file__).resolve().parent
S = W.parent.parent / 'source'
B = Path(os.environ['LEAN_BIN']).expanduser().resolve()
LIB = Path(os.environ['MATHLIB']).expanduser().resolve()
sys.path.insert(0,str(S/'checks'))
from verify_frontier import build_environment, binary_hashes
from verify import AXIOMS, PRIMITIVES, PIN
env = build_environment(W, B, LIB)
assert PIN['lean_commit'] in subprocess.check_output([B/'lean','--version'],text=True)
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def proc(argv, name, outfile=None):
    t = time.monotonic()
    with (W/(name+'.log')).open('wb') as log:
        log.write(('$ '+' '.join(str(x) for x in argv)+'\n').encode());log.flush()
        if outfile:
            with outfile.open('wb') as out: p = subprocess.run(argv,cwd=W,env=env,stdout=out,stderr=log)
        else:
            p = subprocess.run(argv,cwd=W,env=env,stdout=log,stderr=subprocess.STDOUT)
        log.write(f'\n[exit {p.returncode}; elapsed {time.monotonic()-t:.2f} s]\n'.encode())
    return p.returncode
stems = ['Cap76Even','Cap77PositiveResidual22','Cap79','Cap81Triples','Cap83DualApplication']
imports, hashes = {}, {}
def visit(n):
    if n in imports or n=='Mathlib' or n.startswith('Mathlib.'): return
    p = next(p for p in (S/'lean/continuation'/f'{n}.lean', S/'lean'/f'{n}.lean') if p.exists())
    content = p.read_text()
    shutil.copyfile(p,W/p.name)
    hashes[str(p.relative_to(S))] = digest(p)
    imports[n]=list(dict.fromkeys(i for line in content.splitlines() if re.match(r'^\s*(?:public\s+)?import\s+',line) for i in line.split('--',1)[0].split()[line.split('--',1)[0].split().index('import')+1:] if i != 'Mathlib' and not i.startswith('Mathlib.')))
    for d in imports[n]: visit(d)
for x in stems: visit(x)
print(f'{len(imports)} transitive local modules',flush=True)
(W/'environment.json').write_text(json.dumps({'pins':PIN,'binary_sha256':binary_hashes(B),'source_sha256':hashes},indent=2)+'\n')
def build(n):
    modulelog=W/(n+'.module-check.log')
    if '--resume' in sys.argv and (W/(n+'.olean')).exists() and modulelog.exists() and '[exit 0;' in modulelog.read_text():
        return n
    assert proc([B/'lean','-R', W,'-o',n+'.olean', n+'.lean'],n+'.compile') == 0, n
    assert "declaration uses 'sorry'" not in (W/(n+'.compile.log')).read_text(), n
    assert proc([B/'leanchecker',n],n+'.module-check') == 0, n
    return n
order = TopologicalSorter(imports)
order.prepare()
futures = {}
with ThreadPoolExecutor(max_workers=2) as pool:
    while order.is_active():
        for n in order.get_ready(): futures[pool.submit(build,n)]=n
        done,_ = wait(futures,return_when=FIRST_COMPLETED)
        for f in done:
            n=f.result(); del futures[f]; order.done(n); print('built/checked',n,flush=True)
targets = [
 "TriangleFreeTransition.Cap76Even.cap76",
 "TriangleFreeTransition.Cap77PositiveResidual22.cap77OfResidual",
 "TriangleFreeTransition.Cap79.cap79",
 "TriangleFreeTransition.Cap81.cap81",
 "TriangleFreeTransition.Cap83.reedAtCap",
 "TriangleFreeTransition.Audit.reedFrom78",
 "TriangleFreeTransition.Audit.reedFrom76_if_cap77",
]
wrapper = '''import Cap76Even
import Cap77PositiveResidual22
import Cap79
import Cap81Triples
import Cap83DualApplication

namespace TriangleFreeTransition.Audit

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem reedFrom78 (tri : G.CliqueFree 3) (hd : 78 ≤ G.maxDegree) :
    G.chromaticNumber ≤ (G.maxDegree / 2 + 2 : ℕ) := by
  by_cases large : 82 ≤ G.maxDegree
  · exact Cap83.reedAtMaximum G tri large
  · by_cases mid : 80 ≤ G.maxDegree
    · have hp : G.maxDegree / 2 + 2 = 42 := by omega
      rw [hp]
      exact (Cap81.cap81 G tri (fun v => (G.degree_le_maxDegree v).trans (by omega))).chromaticNumber_le
    · have hp : G.maxDegree / 2 + 2 = 41 := by omega
      rw [hp]
      exact (Cap79.cap79 G tri (fun v => (G.degree_le_maxDegree v).trans (by omega))).chromaticNumber_le

theorem reedFrom76_if_cap77 (tri : G.CliqueFree 3) (hd : 76 ≤ G.maxDegree)
    (cap77 : (∀ v, G.degree v ≤ 77) → G.Colorable 40) :
    G.chromaticNumber ≤ (G.maxDegree / 2 + 2 : ℕ) := by
  by_cases high : 78 ≤ G.maxDegree
  · exact reedFrom78 G tri high
  · have hp : G.maxDegree / 2 + 2 = 40 := by omega
    rw [hp]
    by_cases h : G.maxDegree ≤ 76
    · exact (Cap76Even.cap76 G tri (fun v => (G.degree_le_maxDegree v).trans h)).chromaticNumber_le
    · exact (cap77 (fun v => (G.degree_le_maxDegree v).trans (by omega))).chromaticNumber_le

end TriangleFreeTransition.Audit
'''
(W/'AuditAssembly.lean').write_text(wrapper+'\n'+''.join(f'#check {n}\n#print axioms {n}\n' for n in targets))
assert proc([B/'lean','-R',W,'-o','AuditAssembly.olean','AuditAssembly.lean'],'assembly')==0
output=(W/'assembly.log').read_text()
assert "declaration uses 'sorry'" not in output
for n in targets:
    m=re.search(re.escape(f"'{n}'")+r" depends on axioms: \[([^\]]*)\]",output)
    assert m and {a.strip() for a in m[1].split(',')}<=set(AXIOMS),(n,output)
assert proc([B/'leanchecker','AuditAssembly'],'assembly.module-check')==0
application=(S/'checks/Cap77PositiveResidual22Application.lean').read_text()
(W/'Application.lean').write_text(application)
assert proc([B/'lean','-R',W,'Application.lean'],'application-cap77')==0
assert application.count('G.degree v ≤ 77')==1
(W/'Negative.lean').write_text(application.replace('G.degree v ≤ 77','G.degree v ≤ 78'))
assert proc([B/'lean','-R',W,'Negative.lean'],'application-cap78')!=0
err=(W/'application-cap78.log').read_text(); assert 'Type mismatch' in err or 'type mismatch' in err
E=W/'audit-terms.jsonl'
assert proc([B/'leanexport','AuditAssembly','--',*targets,*PRIMITIVES],'export',E)==0
print('export',digest(E),E.stat().st_size,flush=True)
N=W/'nanoda.json'
N.write_text(json.dumps(dict(export_file_path=str(E),use_stdin=False,num_threads=2,permitted_axioms=AXIOMS,unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,stack_size_bytes=1073741824,pp_declars=[],pp_to_stdout=True,print_success_message=True)))
for tool,args in [('nanoda_bin',[N]),('leanchecker-paranoid',['--silent','--from-export',E]),('lean4lean',['--import',E]),('con-leche',[E]),('con-ron',[E]),('leanchecker',['--silent','--from-export',E])]:
    c=proc([B/tool,*args],tool)
    print(tool,c,flush=True)
    if tool=='nanoda_bin': assert c==0 and re.search(r'Checked [\d,]+ declarations with no errors',(W/'nanoda_bin.log').read_text())
    else: assert c==0
