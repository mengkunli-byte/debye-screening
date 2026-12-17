#!/usr/bin/env python3
"""Fresh Lean rebuild and optional independent comparison for AuditDebye checkpoint.
Prerequisite: Lean 4.34.1 on PATH, cached Mathlib (see README.md).
"""
import argparse, hashlib, os, re, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--mathlib',type=Path,required=True,help='built Mathlib checkout')
p.add_argument('--con-leche',type=Path,help='independent checker from Lean 4.37.0')
p.add_argument('--jobs',type=int,default=3)
p.add_argument('--target',choices=('all','screening','plasma_decay','thermodynamic'),default='all')
args=p.parse_args()
root=Path(__file__).resolve().parent
ml=args.mathlib.resolve()
if not (ml/'.lake/build/lib/lean/Mathlib').is_dir():
    raise SystemExit('Build or cache Mathlib before replay.')
version=subprocess.check_output(['lean','--version'],text=True).strip()
if 'version 4.34.1,' not in version:
    raise SystemExit('Expected Lean v4.34.1, found: '+version)
print(version,flush=True)
for record in (root/'SHA256SUMS').read_text().splitlines():
    expected,filename=record.split('  ',1)
    if hashlib.sha256((root/filename).read_bytes()).hexdigest()!=expected:
        raise SystemExit('checksum mismatch: '+filename)
print('Source checksums OK',flush=True)
manifest=hashlib.sha256((ml/'lake-manifest.json').read_bytes()).hexdigest()
if manifest!='8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67':raise SystemExit('Wrong mathlib manifest')
print('Mathlib lake-manifest.json SHA256:',manifest,flush=True)
extra=[str(x) for x in sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))]
extra.append(str(ml/'.lake/build/lib/lean'))
extra.append(str(Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'lib/lean'))
import concurrent.futures as cf
deps={}
def clean(src):
    # Ignore both nested Lean comments and end-of-line comments on this preliminary scan.
    # The independent kernel comparison below remains authoritative.
    lines=[]
    depth=0
    for line in src.splitlines():
        terms=[]
        i=0
        while i<len(line):
            pair=line[i:i+2]
            if pair=='--' and depth==0:break
            if pair=='/-':depth+=1;i+=2;continue
            if pair=='-/' and depth>0:depth-=1;i+=2;continue
            if not depth:terms.append(line[i])
            i+=1
        lines.append(''.join(terms))
    return '\n'.join(lines)
def name(m):return Path(m.replace('.','/')+'.lean')
def collect(m):
    if m in deps or m.startswith('Mathlib.'):return
    s=(root/name(m)).read_text()
    z=clean(s)
    # DBRatioFocus exports a named lemma called admit: do not hide actual tactic placeholders.
    if m == 'DBRatioFocus':
        z=z.replace('lemma admit (h : Admits (ground B H) I) : Admits (ground C H) I := by',
                    'lemma restored (h : Admits (ground B H) I) : Admits (ground C H) I := by')
    if m in ('DBRatioFocus','DBRatioClearance','DBSubFocus'):
        z=z.replace('hf.admit ', 'hf.restored ')
    if re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by|extern|native_decide|axiom)\b',z) or re.search(r'^\s*(axiom|admit)\b',z,re.M):
        raise SystemExit('Found a restricted token in solution module '+m)
    deps[m]=[]
    for dep in re.findall(r'^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)',s,re.M):
        if not dep.startswith('Mathlib.'):
            collect(dep)
            deps[m].append(dep)
main={'all':'AllBundle','screening':'ScreeningBundle','plasma_decay':'PlasmaBundle',
      'thermodynamic':'ThermalBundle'}[args.target]
collect(main)
specs=['screening','plasma_decay','thermodynamic'] if args.target=='all' else [args.target]
targets=['AuditDebye.'+t for t in specs]
with tempfile.TemporaryDirectory() as work:
    build=Path(work)/'solution'
    challenge=Path(work)/'reference'
    build.mkdir()
    challenge.mkdir()
    env=os.environ.copy()
    env['LEAN_NUM_THREADS']='1'
    env['LEAN_PATH']=os.pathsep.join([str(build)]+extra)
    def run(m):
        fn=name(m)
        (build/fn).parent.mkdir(exist_ok=True,parents=True)
        (build/fn).write_bytes((root/fn).read_bytes())
        out=subprocess.run(['lean','-j','1','-DElab.async=false','-o',str(fn.with_suffix('.olean')),str(fn)],cwd=build,env=env,capture_output=True,text=True)
        s=out.stdout+out.stderr
        if out.returncode or 'sorry' in s or 'sorryAx' in s:
            print(s,flush=True)
            raise RuntimeError('failed: '+m)
        if m==main:
            print(s,flush=True)
            for t in targets:
                if ("'"+t+"' depends on axioms: [propext, Classical.choice, Quot.sound]") not in s:
                    raise RuntimeError('unexpected axiom report for '+t)
        if s.count("warning:"):
            print(s,flush=True)
        return s.count('warning:')
    seen,done=set(),set()
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending={}
        while len(done)<len(deps):
            ready=[m for m,v in deps.items() if m not in seen and all(s in done for s in v)]
            ready.sort(key=lambda m:-sum(m in a for a in deps.values()))
            for m in ready[:args.jobs-len(pending)]:
                pending[pool.submit(run,m)]=m
                seen.add(m)
            if not pending:raise SystemExit('import cycle')
            for f in cf.wait(pending.keys(),return_when=cf.FIRST_COMPLETED)[0]:
                m=pending.pop(f)
                warnings=f.result()
                done.add(m)
                print(f'{len(done)}/{len(deps)} {m} accepted ({warnings} warnings)',flush=True)
    print('Lean accepted', len(targets),'target theorem(s).',flush=True)
    if args.con_leche:
        parts=(root/'Challenge.lean.in').read_text().split('-- SPECIFICATION SPLIT')
        if 'screening' not in specs:
            parts[-1]=''
        # Match the proof's C*-algebra complex normed ring instance for the particle integrals.
        # Keep the geometric and field modules independent of this extra Mathlib import.
        if 'plasma_decay' in specs:
            parts[-1]='import Mathlib.Analysis.CStarAlgebra.Classes\n'+parts[-1]
        for nm,fn in [('plasma_decay','Gas.lean.in'),('thermodynamic','Thermo.lean.in')]:
            if nm in specs:
                parts[-1] += "\n" + (root/fn).read_text()
        trusted=env.copy()
        trusted['LEAN_PATH']=os.pathsep.join([str(challenge)]+extra)
        for i,body in enumerate(parts):
            mod='Challenge' if i+1==len(parts) else 'Geometry'+str(i)
            (challenge/(mod+'.lean')).write_text(('import Geometry'+str(i-1)+'\n' if i else '')+body)
            subprocess.run(['lean','-j1','-o',mod+'.olean',mod+'.lean'],cwd=challenge,
                           env=trusted,check=True)
        checker=args.con_leche.resolve()
        print('con-leche SHA256:',hashlib.sha256(checker.read_bytes()).hexdigest(),flush=True)
        subprocess.run([str(checker),'--olean','--compare','--verified',
                        '--jobs='+str(args.jobs),'--progress=20s',*['--constant='+t for t in targets],
                        '--trusted-search-path='+trusted['LEAN_PATH'],
                        '--search-path='+env['LEAN_PATH'],'Challenge',main],
                       env=env,cwd=challenge,check=True)
        print('Independent kernel comparison passed.',flush=True)
