"""Preserve every source digit while changing the literal loader only.
All quoted tokens are lower-/uppercase ASCII hexadecimal natural numbers.
"""
from pathlib import Path
from hashlib import sha256
import re,json,sys
head=b'import SegmentTransfer.HexLiteral\n'
pat=rb'\b0x[0-9a-fA-F]{64,}\b'
def decoded(data):
    if not data.startswith(head):return data
    return re.sub(rb'bookHex% "('+pat+rb')"',rb'\1',data[len(head):])
def digest(data):return sha256(data).hexdigest()
def hex_load(data):
    assert b'bookHex%' not in data
    return head+re.sub(rb'('+pat+rb')',rb'bookHex% "\1"',data)
def validated(path,index):
    data=path.read_bytes()
    if path.name not in index:
        if data.startswith(head):raise RuntimeError('unlisted reader '+path.name)
        return data
    item=index[path.name]
    original=decoded(data)
    if digest(original)!=item['original'] or digest(data)!=item['current'] or hex_load(original)!=data:
        raise RuntimeError('hexadecimal witness mismatch '+path.name)
    toks=re.findall(pat,original)
    if len(toks)!=item['literals'] or sum(map(len,toks))!=item['characters']:
        raise RuntimeError('hexadecimal count mismatch '+path.name)
    return original
def install(i):
    assert i in (0,4,6,7)
    root=Path('src/SegmentTransfer')
    name=f'TemplateRow{i}Data.lean'
    assert not Path(f'receipts/SegmentTransfer.TemplateRow{i}Data.json').exists()
    p=root/name
    orig=Path('derivation/original' if i==7 else 'derivation/rows')/name
    if i!=7:
        meta=json.loads(Path('derivation/derived.json').read_text(encoding='utf8'))
        expected=meta[str(i)]['generated'][name]
    else:
        original=json.loads(Path('SOURCE.json').read_text(encoding='utf8'))['modules']
        expected=next(x['sha256'] for x in original if Path(x['path']).name==name)
    data=orig.read_bytes()
    encoded=hex_load(data)
    assert digest(data)==expected and decoded(encoded)==data
    assert p.read_bytes() in (data,encoded)
    literals=re.findall(pat,data)
    assert len(literals)>30
    index=Path('derivation/hex-literals.json')
    doc=json.loads(index.read_text(encoding='utf8')) if index.exists() else {}
    doc[name]=dict(original=expected,current=digest(encoded),literals=len(literals),characters=sum(map(len,literals)))
    index.write_bytes(json.dumps(doc,indent=2).encode())
    p.write_bytes(encoded)
    print(name,doc[name])
if __name__=='__main__':
    for i in sys.argv[1:]:install(int(i))
