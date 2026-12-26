"""Read the original 109-dimensional second-prime witness through the same
hexadecimal literal syntax used for the large template arrays."""
from pathlib import Path
import re,json
from hexpayload import decoded,hex_load,digest,pat

def install():
    p=Path('src/PrefixSecondPrime/Witness11.lean')
    assert not Path('receipts/PrefixSecondPrime.Witness11.json').exists()
    idx=Path('derivation/prime-hex.json')
    before=decoded(p.read_bytes())
    record=json.loads(Path('derivation/widened.json').read_text(encoding='utf8'))['11_257']
    if record['current']!=digest(before):raise ValueError('unrecognized widened matrix')
    data=hex_load(before)
    if decoded(data)!=before:raise ValueError('irreversible replacement')
    nums=re.findall(pat,before)
    if len(nums)!=217:raise ValueError('unexpected number of long literals')
    meta={p.name:dict(original=digest(before),current=digest(data),literals=len(nums),characters=sum(map(len,nums)))}
    p.write_bytes(data)
    idx.write_bytes(json.dumps(meta,indent=2).encode())
    print('Checked 217 unchanged source tokens',meta)
if __name__=='__main__':install()
