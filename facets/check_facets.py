"""Check source integrity and the scope of the two saved Lean receipts.

This is a consistency check. Run verify_facets.py for a new proof replay.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CERT = HERE/'verification'
MAIN = 'ea38da118280027b67fe26040ccd2bfd00df9b11a083d48f92a6ad1fb8c0b0c8'
ADDED = '205d917033db2db3a06a589be9a978a5063b3ed029eb5b5a77817b96331834fc'
INVENTORY = 'fae90e26e28ca01e7540a5af422aa382b1f9547c565c8d682a4c96c4626fa7c2'
CONTROL = '944211f39b20279287058899405ddc61ca0c97152544f299cb2373bc75b2c273'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = ['FacetRegion','FacetChord','FacetCount','FacetMinimum','FacetCost','FacetJournal']

def check(ok, what):
    if not ok:
        raise ValueError(what)

def sha(file):
    with file.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def load(file):
    return json.loads(file.read_bytes())

def verify_build(r, stored, folder=None):
    check(r['toolchain']=='leanprover/lean4:v4.35.0' and r['finished'] is True, 'toolchain and status')
    check(r['modules']==MODULES, 'module list')
    for key in ('sources','roots','theorem_axioms'):
        check(r[key]==stored[key],key)
    for key in ('driver','targets','lean','release_receipt_sha256'):
        check(r['inputs'][key]==stored['inputs'][key],key)
    check(set(r['objects'])==set(MODULES), 'object list')
    check(set(r['axioms'])==AXIOMS and set(r['theorem_axioms'])==set(r['roots']), 'axiom list')
    check(all(set(row)<=AXIOMS for row in r['theorem_axioms'].values()), 'unexpected axiom')
    needed={'version','axioms-audit'} | {a+m for m in MODULES for a in ['compile-','replay-']}
    if r['external']:
        needed.update(['export','nanoda','con-ron','con-leche'])
    check(needed<=set(r['checks']) and all(v['rc']==0 for v in r['checks'].values()), 'checks')
    if folder is not None:
        for m,h in r['objects'].items():
            check(sha(folder/'build'/(m+'.olean'))==h, m+' object')
            check(sha(folder/'source'/(m+'.lean'))==r['sources'][m+'.lean'], m+' source')
        for k,h in r['checks'].items():
            check(sha(folder/(k+'.log'))==h['log_sha256'], k+' log')
        if r['external']:
            check(sha(folder/'joint.export')==r['checks']['export']['sha256'], 'new export')
            verify_inventory(load(folder/'inventory.json'), r)

def verify_inventory(inv, r):
    check(inv['export_sha256']==r['checks']['export']['sha256'], 'export hash')
    check(set(inv['axiom_declarations'])==AXIOMS, 'export axioms')
    check(inv['target_count']==26 and set(inv['targets'])==set(r['roots']), 'export targets')
    check(all(t['proof_expression'] is not None for t in inv['targets'].values()), 'proof terms')
    check(inv['metadata']['lean']['version']=='4.35.0', 'export version')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('base',type=Path,help='directory containing the main source release')
    ap.add_argument('--build',type=Path,help='also check a fresh verify_facets.py output directory')
    args=ap.parse_args()
    base=args.base.resolve()
    m=HERE/'SHA256SUMS.txt'
    actual={p.relative_to(HERE).as_posix():sha(p) for p in HERE.rglob('*') if p.is_file() and p!=m}
    expected=''.join(h+'  '+n+'\n' for n,h in sorted(actual.items()))
    check(m.read_bytes()==expected.encode(), 'supplement manifest')
    check(sha(CERT/'receipt.json')==ADDED and sha(CERT/'inventory.json')==INVENTORY, 'supplement receipts')
    r=load(CERT/'receipt.json')
    check(r['external'] is True, 'external check status')
    check(sha(base/'verification/receipt.json')==MAIN, 'wrong main source release')
    b=load(base/'verification/receipt.json')
    check(len(b['sources'])==148 and 'Q21.journal' in b['roots'], 'main source scope')
    check({p.relative_to(base/'lean').as_posix():sha(p) for p in (base/'lean').rglob('*.lean')}==b['sources'], 'main Lean files')
    check(r['inputs']['previous_receipt_sha256']==r['inputs']['release_receipt_sha256']==MAIN, 'main link')
    check(r['inputs']['driver']=={'main/audit.py':sha(base/'audit.py'),'verify_facets.py':sha(HERE/'verify_facets.py')}, 'drivers')
    check(r['inputs']['targets']=={k:sha(HERE/k) for k in ('entry.txt','roots.txt','lean-toolchain')}, 'target files')
    check(r['roots']==(HERE/'roots.txt').read_text(encoding='utf8').splitlines(), 'targets')
    check(len(set(r['roots']))==len(r['roots'])==26 and {'Q21.journal','Q21.journal_facets','Q21.Polyhedron.cost_iff'}<=set(r['roots']), 'target scope')
    check({p.relative_to(HERE/'lean').as_posix():sha(p) for p in (HERE/'lean').rglob('*.lean')}==r['sources'], 'supplement Lean files')
    check(r['sources']=={m+'.lean':r['inputs']['lean'][m] for m in MODULES}, 'driver input')
    for n in r['sources']:
        check(not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|implemented_by)\b',(HERE/'lean'/n).read_text(encoding='utf8')), n)
    verify_build(r,r)
    inv=load(CERT/'inventory.json')
    verify_inventory(inv,r)
    check(inv['non_constructor_non_recursor_count']==21206, 'recorded declaration count')
    for name in ('con-ron','con-leche'):
        f=CERT/(name+'.txt')
        check(sha(f)==r['checks'][name]['log_sha256'] and 'accepted 21206 declarations (--verified)' in f.read_text(encoding='utf8'),name)
    check(sha(HERE/'control.py')==CONTROL,'control script')
    data=json.loads(subprocess.check_output([sys.executable,'-I','-B',str(HERE/'control.py')]))
    check(data==load(CERT/'control.json') and data['status']=='PASS', 'dimension control')
    if args.build:
        verify_build(load(args.build/'receipt.json'),r,args.build)
    print(json.dumps(dict(consistent=True,main_modules=148,additional_modules=len(MODULES),
                          targets=len(r['roots']),checked_local_receipt=bool(args.build),
                          supplementary_export=inv['export_sha256'],proof_replayed_by_this_script=False)))

if __name__=='__main__':
    main()
