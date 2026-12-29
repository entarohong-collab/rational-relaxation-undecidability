"""Replay the six geometric modules after a successful build of the main sources."""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

HERE = Path(__file__).resolve().parent
MODULES = ('FacetRegion', 'FacetChord', 'FacetCount', 'FacetMinimum', 'FacetCost', 'FacetJournal')
BASE_RECEIPT = 'ea38da118280027b67fe26040ccd2bfd00df9b11a083d48f92a6ad1fb8c0b0c8'

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True)+'\n', encoding='utf8', newline='\n')

def verify_base(base, previous):
    ref = base/'verification/receipt.json'
    require(sha(ref) == BASE_RECEIPT, 'main release receipt mismatch')
    r = json.loads(ref.read_bytes())
    require(sha(base/'audit.py') == r['inputs']['driver']['audit.py'], 'audit.py')
    require(sha(base/'verify.py') == r['inputs']['driver']['verify.py'], 'verify.py')
    require(sha(base/'inspect_export.py')=='2eae61070c04a6dc45c259e1abb313b9ab9d9d3301d074bba612df0e122ddb63', 'export inventory program')
    require(len(r['sources']) == 148, 'main module count')
    src = {p.relative_to(base/'lean').as_posix(): sha(p) for p in (base/'lean').rglob('*.lean')}
    require(src == r['sources'], 'main sources')
    seen = json.loads((previous/'receipt.json').read_bytes())
    require(seen['finished'] and seen['sources'] == src and seen['inputs'] == r['inputs'], 'base build')
    require(seen['toolchain'] == r['toolchain'] and seen['theorem_axioms'] == r['theorem_axioms'], 'base axioms')
    require(set(seen['objects']) == set(r['objects']), 'module inventory')
    for key, h in seen['objects'].items():
        rel = key.replace('.', '/')
        require(sha(previous/'build'/(rel+'.olean')) == h, rel)
        require(sha(previous/'source'/(rel+'.lean')) == src[rel+'.lean'], rel)
        for op in ('compile-', 'replay-'):
            require(seen['checks'][op+key]['rc'] == 0, op+key)
    return sha(previous/'receipt.json')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path, help='extracted Undecidability source directory')
    parser.add_argument('previous', type=Path, help='finished main verify.py build directory')
    parser.add_argument('destination', type=Path, help='new directory for this check')
    parser.add_argument('--external', action='store_true')
    parser.add_argument('--replayers', type=int, choices=(1,2), default=1)
    args=parser.parse_args()
    base,prev,dest=[p.resolve() for p in (args.base,args.previous,args.destination)]
    require(not any(dest.is_relative_to(p) for p in (HERE,base,prev)), 'choose a separate destination')
    base_sha = verify_base(base,prev)
    names=[HERE/'lean'/(k+'.lean') for k in MODULES]
    require(set(names) == set((HERE/'lean').rglob('*.lean')), 'supplement module list')
    targets={p:sha(HERE/p) for p in ('entry.txt','roots.txt','lean-toolchain')}
    require((HERE/'entry.txt').read_text().strip() == MODULES[-1], 'entry')
    require(sha(HERE/'lean-toolchain') == sha(base/'lean-toolchain'), 'toolchain')
    dest.mkdir(parents=True)
    src,build=dest/'source',dest/'build'
    src.mkdir()
    build.mkdir()
    os.environ['LEAN_PATH']=os.pathsep.join([str(build),str(prev/'build'),os.environ.get('LEAN_PATH','')])
    sys.path.insert(0,str(base))
    from audit import audit
    specs=dict(lean={p.stem:sha(p) for p in names}, targets=targets,
               driver={'verify_facets.py':sha(Path(__file__)), 'main/audit.py':sha(base/'audit.py')},
               previous_receipt_sha256=base_sha, release_receipt_sha256=BASE_RECEIPT)
    save(dest/'inputs.json',specs)
    def run(key, cmd):
        start=time.monotonic()
        p=sp.run(cmd, cwd=src, stdout=sp.PIPE, stderr=sp.STDOUT)
        log=dest/(key+'.log')
        log.write_bytes(p.stdout)
        rec=dict(rc=p.returncode, seconds=round(time.monotonic()-start,3), log_sha256=sha(log))
        save(dest/(key+'.json'),rec)
        print(key, rec['rc'], rec['seconds'], flush=True)
        require(p.returncode==0, key+' '+p.stdout.decode('utf8','replace')[:1200])
        return p.stdout.decode('utf8','replace')
    require(re.search(r'version 4\.35\.0(?:,|\))',run('version',['lean','--version'])), 'Lean 4.35.0 required')
    with cf.ThreadPoolExecutor(args.replayers) as pool:
        tasks=[]
        for p in names:
            n=p.stem
            code=p.read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|implemented_by)\b',code), n)
            shutil.copyfile(p,src/p.name)
            obj=build/(n+'.olean')
            run('compile-'+n,['lean','-j','2','-DwarningAsError=true','--tstack=400000',
                              '-R',str(src),'-o',str(obj),p.name])
            save(dest/('build-'+n+'.json'),[sha(p),sha(obj)])
            tasks.append(pool.submit(run,'replay-'+n,['leanchecker','--tstack=400000',n]))
        for task in tasks:
            task.result()
    audit(dest,HERE,names,run,args.external)
    require(verify_base(base,prev)==base_sha,'main check changed')
    if args.external:
        out=run('inventory',[sys.executable,'-I','-B',str(base/'inspect_export.py'),str(dest/'joint.export'),
                             '--roots',str(HERE/'roots.txt'),'--json'])
        save(dest/'inventory.json',json.loads(out))
if __name__ == '__main__':
    main()
