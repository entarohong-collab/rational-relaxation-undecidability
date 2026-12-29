"""Rebuild the Lean sources in a fresh directory and replay all local modules."""
import os, sys, re, json, hashlib, argparse, shutil, time, concurrent.futures as cf
import subprocess as sp
from pathlib import Path

source = Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p, j):
    p.write_text(json.dumps(j, indent=2, sort_keys=True) + '\n',encoding='utf8', newline='\n')
def runcheck(dest, args, names):
    src = dest/'source'
    out = dest/'build'
    src.mkdir(exist_ok=True)
    out.mkdir(exist_ok=True)
    env=os.environ.copy()
    env['LEAN_PATH']=str(out)+os.pathsep+env.get('LEAN_PATH','')
    def run(key,cmd):
        t=time.monotonic()
        res=sp.run(cmd,cwd=src,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
        log=dest/(key+'.log')
        log.write_bytes(res.stdout)
        info=dict(rc=res.returncode,seconds=round(time.monotonic()-t,3),log_sha256=sha(log))
        write(dest/(key+'.json'),info)
        print(key, info['rc'], info['seconds'],flush=True)
        if res.returncode:
            raise RuntimeError(key+': '+res.stdout.decode('utf8','replace')[:1500])
        return res.stdout.decode('utf8','replace')
    if not re.search(r'version 4\.35\.0(?:,|\))', run('version',['lean','--version'])):
        raise ValueError('Expected Lean 4.35.0')
    deps={}
    hashes={}
    for path in names:
        rel=path.relative_to(source/'lean')
        name='.'.join(rel.with_suffix('').parts)
        txt=path.read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b', re.sub(r'(?s)/-.*?-/|--[^\n]*',' ',txt)):
            raise ValueError(str(rel))
        (src/rel).parent.mkdir(parents=True,exist_ok=True)
        (out/rel).parent.mkdir(parents=True,exist_ok=True)
        if (src/rel).exists() and sha(src/rel)!=sha(path):
            raise ValueError('changed input '+str(path))
        shutil.copyfile(path,src/rel)
        hashes[name]=sha(path)
        deps[name]={s for s in re.findall(r'^import ([\w.]+)',txt,re.M) if s!='Std' and not s.startswith('Mathlib')}
    def build(name):
        rel=name.replace('.','/')
        obj=out/(rel+'.olean')
        stamp=dest/('build-'+name+'.json')
        if args.resume and stamp.exists():
            expected=json.loads(stamp.read_text())
            if [hashes[name],sha(obj)]!=expected:raise ValueError('stale artifact '+name)
            return
        run('compile-'+name,['lean','-j',str(args.threads),*(['-DautoImplicit=false'] if name.startswith('Hilbert10.') else []),'-DwarningAsError=true','--tstack=400000','-R',str(src),'-o',str(obj),rel+'.lean'])
        write(stamp,[hashes[name],sha(obj)])
    def replay(name):
        stamp=dest/('replay-'+name+'.json')
        if args.resume and stamp.exists() and json.loads(stamp.read_text())['rc']==0:return
        run('replay-'+name,['leanchecker','--tstack=400000',name])
    done=set()
    launched=set()
    rq=[]
    with cf.ThreadPoolExecutor(args.jobs) as bc, cf.ThreadPoolExecutor(args.replayers) as rp:
        running={}
        while len(done)<len(deps):
            for n in sorted(deps):
                if n not in launched and deps[n]<=done and len(running)<args.jobs:
                    running[bc.submit(build,n)]=n
                    launched.add(n)
            if not running:raise ValueError(str(set(deps)-done))
            for x in cf.wait(running,return_when=cf.FIRST_COMPLETED)[0]:
                x.result()
                n=running.pop(x)
                done.add(n)
                rq.append(rp.submit(replay,n))
        for x in rq:x.result()
    return run
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('dest',type=Path)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--threads',type=int,default=4)
    ap.add_argument('--replayers',type=int,default=1)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--external',action='store_true')
    ap.add_argument('--source',type=Path,default=source)
    args=ap.parse_args()
    if not all(v >= 1 for v in (args.jobs,args.threads,args.replayers)):
        ap.error('threads, jobs and replayers must be positive')
    dest=args.dest.resolve()
    if dest.is_relative_to(args.source.resolve()/'lean'):
        ap.error('do not place the build directory under lean/')
    dest.mkdir(parents=True,exist_ok=args.resume)
    source=args.source.resolve()
    names=sorted((source/'lean').rglob('*.lean'))
    if not names:
        ap.error('no Lean modules found')
    def module(p): return '.'.join(p.relative_to(source/'lean').with_suffix('').parts)
    spec=dict(lean={module(p):sha(p) for p in names},
              driver={k:sha(Path(__file__).with_name(k)) for k in ('verify.py','audit.py')},
              targets={k:sha(source/k) for k in ('entry.txt','roots.txt','lean-toolchain')})
    if args.resume:
        if not (dest/'inputs.json').is_file() or json.loads((dest/'inputs.json').read_bytes())!=spec:
            ap.error('the source list or verification inputs have changed. Use a new directory')
    else:
        write(dest/'inputs.json',spec)
    tools=['lean','leanchecker']
    if args.external: tools+=['leanexport','nanoda_bin','con-ron','con-leche']
    for t in tools:
        if not shutil.which(t): ap.error('executable not found: '+t)
    run=runcheck(dest,args,names)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from audit import audit
    audit(dest,source,names,run,args.external)
