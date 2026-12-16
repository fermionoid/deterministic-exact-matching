"""Compile the repository Lean files and audit their printed axiom dependencies.

Run as python3 -B verify_all_lean.py from research/ with Lean 4.37.0 on
PATH. Only use trusted source directories. The module compiler runs Lean
metaprograms. No dependency manager, model server or network is needed.
"""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
from tempfile import TemporaryDirectory

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def check(root, lean="lean", roots=None, log=None):
    root=Path(root).resolve()
    log=None if log is None else Path(log).resolve()
    info=dict(modules=0, reports=0, targets={}, axioms=[])
    def record(s):
        if log:
            with log.open("a",encoding="utf-8") as dst:
                dst.write(s+"\n")
    def run(args, env):
        r=subprocess.run(args,cwd=root,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,encoding='utf-8',errors='replace')
        record(r.stdout)
        if r.returncode:
            raise RuntimeError(r.stdout[-2600:])
        return r.stdout
    with TemporaryDirectory(prefix='matching-olean-') as tmp:
        env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS='1')
        version=run([lean,"--version"],env).strip()
        if not re.search(r'\bversion 4\.37\.0\b',version):
            raise RuntimeError("Expected Lean 4.37.0, got "+version)
        info['toolchain']=version
        compiled=set()
        seen=set()
        def build(name):
            if name=='Init' or name in compiled:
                return
            if name in seen:
                raise ValueError("import cycle "+name)
            seen.add(name)
            path=Path(*name.split('.')).with_suffix('.lean')
            text=(root/path).read_text(encoding="utf-8")
            for dep in re.findall(r'^import\s+([\w.]+)',text,re.M):
                build(dep)
            obj=Path(tmp)/path.with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            record("Module "+name)
            out=run([lean,"-j1","-DwarningAsError=true","-o",str(obj),str(path)],env)
            tests=re.findall(r'^#print axioms\s+([\w.]+)',text,re.M)
            reports={a:set(x.strip() for x in b.split(',') if x.strip())
                     for a,b in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",out)}
            for tgt in re.findall(r"'([\w.]+)' does not depend on any axioms",out):
                reports[tgt]=set()
            for tgt in tests:
                if tgt not in reports:
                    names=[a for a in reports if a.endswith('.'+tgt)]
                    if len(names)==1:
                        tgt=names[0]
                if tgt not in reports or reports[tgt]-ALLOWED:
                    raise ValueError((name,tgt,reports.get(tgt),out[-260:]))
                info["targets"][tgt]=sorted(reports[tgt])
            info["reports"]+=len(tests)
            compiled.add(name)
        if roots is None:
            roots=sorted('.'.join(p.relative_to(root).with_suffix('').parts)
                         for p in root.rglob('*.lean')
                         if not any(c.startswith('.') for c in p.relative_to(root).parts))
        for mod in roots:
            build(mod)
        info['modules']=len(compiled)
        info['axioms']=sorted({a for r in info['targets'].values() for a in r})
        info['files']=sorted(compiled)
        return info


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",default='lean')
    p.add_argument("--log")
    p.add_argument("--output")
    p.add_argument("modules",nargs="*")
    args=p.parse_args()
    res=check(Path(__file__).parent,args.lean,args.modules or None,args.log)
    if args.output:
        Path(args.output).write_text(json.dumps(res,indent=2)+"\n",encoding='utf-8')
    print(json.dumps({k:res[k] for k in ['toolchain','modules','reports','axioms']}))
