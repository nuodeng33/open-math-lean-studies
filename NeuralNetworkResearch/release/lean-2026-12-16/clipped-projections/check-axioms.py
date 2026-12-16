import pathlib,re,sys
out=pathlib.Path(sys.argv[1])
for line in pathlib.Path('targets.txt').read_text().splitlines():
    mod,name=line.split()
    log=(out/(mod+'.log')).read_text()
    m=re.search(r"^'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log,re.M)
    assert m is not None, f"missing axiom report: {name}"
    axs=set(map(str.strip,m[1].split(','))) if m[1] else set()
    assert axs=={'propext','Classical.choice','Quot.sound'}, (name,axs)
for log in out.glob('*.log'):
    assert not re.search(r'sorryAx|declaration uses .sorry.|\berror:',log.read_text()), log
print('Replay passed: only propext, Classical.choice, Quot.sound.')
