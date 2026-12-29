"""Audit named declarations, then optionally run independent proof checkers."""
import os, re, json, subprocess, time, hashlib
from pathlib import Path

allowed = {'Classical.choice','propext','Quot.sound'}
def sha(p):
    with p.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def audit(dest,source,names,run,external):
    src=dest/'source'
    build=dest/'build'
    roots=(source/'roots.txt').read_text(encoding='utf8').splitlines()
    if not roots or len(set(roots))!=len(roots):
        raise ValueError('Missing or duplicated targets')
    entry=(source/'entry.txt').read_text(encoding='utf8').strip()
    if not re.fullmatch(r'[a-zA-Z0-9_.]+',entry): raise ValueError('invalid root')
    code='import '+entry+'\n'+''.join('#print axioms '+s+'\n' for s in roots)
    (src/'Audit.lean').write_text(code,encoding='utf8',newline='\n')
    log=run('axioms-audit',['lean','-j','4','-DwarningAsError=true','Audit.lean'])
    result={}
    for name in roots:
        m=re.search("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
        if m:
            ax=sorted(s.strip() for s in m.group(1).split(',') if s.strip())
        elif "'"+name+"' does not depend on any axioms" in log: ax=[]
        else: raise ValueError('Audit output missing for '+name)
        if not set(ax)<=allowed:raise ValueError(name+str(ax))
        result[name]=ax
    if external:
        export=dest/'joint.export'
        env=os.environ.copy()
        env['LEAN_PATH']=str(build)+os.pathsep+env.get('LEAN_PATH','')
        start=time.monotonic()
        with export.open('wb') as out:
            r=subprocess.run(['leanexport',entry,'--',*roots],cwd=src,env=env,
                             stdout=out,stderr=subprocess.PIPE)
        (dest/'export.log').write_bytes(r.stderr)
        if r.returncode or export.stat().st_size<10000:
            raise RuntimeError(r.stderr.decode('utf8','replace')[-900:])
        rec=dict(seconds=round(time.monotonic()-start,3),rc=r.returncode,
                 size=export.stat().st_size,sha256=sha(export),log_sha256=sha(dest/'export.log'))
        (dest/'export.json').write_text(json.dumps(rec),encoding='utf8')
        print('export',rec,flush=True)
        cfg=dest/'nanoda-config.json'
        cfg.write_text(json.dumps(dict(export_file_path=str(export),use_stdin=False,
                       permitted_axioms=sorted(allowed),unpermitted_axiom_hard_error=True,
                       nat_extension=True,string_extension=True)),encoding='utf8')
        run('nanoda',['nanoda_bin',str(cfg)])
        counts=[]
        for name in ['con-ron','con-leche']:
            args=['--jobs=2'] if name=='con-leche' else []
            res=run(name,[name,'--verified',*args,str(export)])
            found=re.search(r'accepted (\d+) declarations',res)
            if not found or int(found[1])<len(roots):
                raise ValueError(res[:300])
            counts.append(int(found[1]))
        if counts[0]!=counts[1]:raise ValueError('declaration counts disagree')
    checks={}
    objs={}
    sources={}
    modules=[]
    keys=['version','axioms-audit']
    for f in names:
        rel=f.relative_to(source/'lean')
        name='.'.join(rel.with_suffix('').parts)
        modules.append(name)
        sources[rel.as_posix()]=sha(f)
        objs[name]=sha(build/rel.with_suffix('.olean'))
        state=json.loads((dest/('build-'+name+'.json')).read_text())
        if [sha(src/rel),objs[name]]!=state or state[0]!=sha(f):
            raise ValueError('file changed '+name)
        keys+=['compile-'+name,'replay-'+name]
    if external:keys+=['export','nanoda','con-leche','con-ron']
    for k in keys:
        check=json.loads((dest/(k+'.json')).read_text())
        if check['rc']!=0 or check['log_sha256']!=sha(dest/(k+'.log')):
            raise ValueError(k)
        if k in ['nanoda','con-ron','con-leche','version']:
            check['summary']=(dest/(k+'.log')).read_text(encoding='utf8').strip()[-280:]
        checks[k]=check
    receipt=dict(inputs=json.loads((dest/"inputs.json").read_bytes()),finished=True,external=external,roots=roots,modules=modules,
                 sources=sources,objects=objs,checks=checks,
                 axioms=sorted(set().union(*result.values())),theorem_axioms=result,
                 toolchain='leanprover/lean4:v4.35.0')
    (dest/'receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n',
                                       encoding='utf8',newline='\n')
    print('OK',len(modules),'modules',len(roots),'targets')
