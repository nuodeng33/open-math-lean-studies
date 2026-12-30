"""Rebuild every local source using Lean 4.37.1 with Std, then replay the import closure."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os,re,subprocess

if not __debug__:
    raise SystemExit("Run without Python optimization.")
ROOT=Path(__file__).resolve().parent
MODULES=["Extraction","FourRows","Hidden","Million","Occupied","Reserve","Variance"]
TOTAL=70
CHECK='KummerAlgebraCheck'
Axioms={'propext','Quot.sound','Classical.choice'}


def run():
    version=subprocess.check_output(['lean','--version'],encoding='utf8').strip()
    assert 'version 4.37.1,' in version
    print(version,flush=True)
    with TemporaryDirectory() as tmp:
        env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS='1')
        flags=['--trust=0','-j1','-DwarningAsError=true']
        def command(*args):
            p=subprocess.run(args,cwd=tmp,env=env,capture_output=True,encoding='utf8')
            if p.returncode:
                print(p.stdout,p.stderr,flush=True)
                raise RuntimeError(args)
            return p.stdout+p.stderr
        names=set()
        print('Recompiling local files',*flags,flush=True)
        for mod in MODULES:
            fn=mod+'.lean'
            b=(ROOT/fn).read_bytes()
            s=b.decode('utf8')
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|run_tac|run_cmd|ofReduceBool|ofReduceNat|sorryAx)\b',s)
            assert re.findall(r'^import (\S+)',s,re.M)==['Std']
            ns,=re.findall(r'^namespace (\S+)',s,re.M)
            expected={ns+'.'+name for name in re.findall(r'^theorem (\w+)',s,re.M)}
            assert len(expected)==len(re.findall(r'^#print axioms ',s,re.M))
            print(mod,sha256(b).hexdigest(),flush=True)
            (Path(tmp)/fn).write_bytes(b)
            result=command('lean',*flags,'-o',mod+'.olean',fn)
            print(result,end='',flush=True)
            seen=set()
            for name,axs in re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",result,re.M):
                assert name not in seen and name not in names
                assert {a.strip() for a in axs.split(',') if a.strip()}<=Axioms
                seen.add(name)
            assert seen==expected,seen^expected
            names.update(seen)
        assert len(names)==TOTAL
        print('Axiom audit PASS:',TOTAL,'declarations',flush=True)
        header=''.join('import '+m+'\n' for m in MODULES)
        (Path(tmp)/(CHECK+'.lean')).write_bytes(header.encode())
        command('lean',*flags,'-o',CHECK+'.olean',CHECK+'.lean')
        print('leanchecker --fresh',CHECK,flush=True)
        result=command('leanchecker','--verbose','--fresh',CHECK)
        print(result.strip(),flush=True)
        assert 'replaying '+CHECK+' with --fresh' in result
        print('Kernel replay PASS',flush=True)


if __name__=='__main__':
    run()
