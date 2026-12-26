"""Cross-check the interpreted natural-number witnesses, field by field and in order.
The independent Python reader accepts only the original raw hexadecimal tokens.
"""
from pathlib import Path
import json, re
from hexpayload import validated,pat

def commands(rows):
    result=''
    for i in rows:
        result+=f'''
run_cmd do
  let w := MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateRow{i}.wit_row{i}
  let entries := w.vInvChunks ++ w.aInvChunks.flatten ++ w.xChunks.flatten ++
    w.cxRows.flatten ++ w.sRows ++ w.sInvChunks
  for x in entries do
    if x ≥ 2^252 then
      let mut limbs : Array Nat := #[]
      for j in [:((x.log2+64)/64)] do
        limbs := limbs.push ((x >>> (64*j)) % 2^64)
      logInfo m!"WITNESS {i} {{(toJson limbs).compress}}"
'''
    return result

def payload(root,txt,only=None,prime=False):
    path='derivation/prime-hex.json' if prime else 'derivation/hex-literals.json'
    rows=json.loads((root/path).read_text(encoding='utf8'))
    values={}
    for tag,raw in re.findall(r'^WITNESS (\d+) (.+)$',txt,re.M):
        limbs=json.loads(raw)
        if not limbs or any(type(x)!=int or x<0 or x>=2**64 for x in limbs) or not limbs[-1]:
            raise ValueError('non-canonical limb record')
        num=int.from_bytes(b''.join(x.to_bytes(8,'little') for x in limbs),'little')
        values.setdefault(int(tag),[]).append(num)
    expected={}
    for nm in rows:
        i=11 if prime else int(nm.removeprefix('TemplateRow').removesuffix('Data.lean'))
        if only is not None and i not in only:continue
        family='PrefixSecondPrime' if prime else 'SegmentTransfer'
        orig=validated(root/'src'/family/nm,rows)
        expected[i]=[int(tok,16) for tok in re.findall(pat,orig)]
    if expected!=values:raise ValueError(('witness mismatch',[(k,len(v)) for k,v in values.items()]))
    print('Validated',sum(map(len,values.values())),'long natural numbers from the actual witness fields.',flush=True)

def augment(dst,folder):
    rows=json.loads((folder/'derivation/hex-literals.json').read_text(encoding='utf8'))
    ids=sorted(int(nm.removeprefix('TemplateRow').removesuffix('Data.lean')) for nm in rows)
    text=dst.read_text(encoding='utf8').split('\n-- Long coefficient audit\n',1)[0]
    dst.write_bytes((text+'\n-- Long coefficient audit\n'+commands(ids)).encode())

def prime_augment(dst):
    head=dst.read_text(encoding='utf8').split('\n-- Long coefficient audit\n',1)[0]
    command='''
run_cmd do
  let entries := Array.ofFn MF25.PrefixFreedom.SecondPrime.Witness11.rawValue ++
    Array.ofFn MF25.PrefixFreedom.SecondPrime.Witness11.quotientValue
  for x in entries do''' + commands([11]).split('  for x in entries do',1)[1]
    dst.write_bytes((head+'\n-- Long coefficient audit\n'+command).encode())

