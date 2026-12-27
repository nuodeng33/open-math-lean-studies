"""Build a cross-reference from the original ReviewB input to published artifacts."""
import argparse
from collections import Counter
import json
import lzma
from pathlib import Path
import re

from evidence import Local, line_of, load, need, packet, read, remote, sha, source

HERE = Path(__file__).resolve().parent
ARCHIVE = 'Monograph/ABC/ReviewB/bases.json.xz'
ORIGINAL = 'cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425'
BR = 'MultiplicationBudget.BReflection.'
PENDING = BR + 'Semilinear.SecondPole.Directional.Pending.'
FIVE = (273, 276, 277, 278, 279)
ARCHIVED = (109, 155, 157, 158, 159, 160, 161, 162, 178, 180, 182, 186, 188)
OCTIC = (177, 178, 179, 185, 186, 187)
LINK177 = '6133c45d0be7a40da713615b5baa25f3d093bea47364a99b5a5bf98359739902'


def original(raw):
    need(sha(raw) == ORIGINAL, ARCHIVE)
    a = json.loads(lzma.decompress(raw))
    need(len(a) == 335, 'system count')
    rows = []
    for i, (group, name, text, basis, _) in enumerate(a):
        v, p, body = text.split('\n', 2)
        variables = v.split(',')
        eq = sum(bool(x.strip()) for x in body.split(','))
        goal = 'afsnm' if i in OCTIC else 'bwgr' if i == 193 else '1'
        reduced = {x.strip() for x in basis.split('[')[1].split(']')[0].split(',')}
        need(reduced == {'1'} if goal == '1' else
             all(x in variables and f'1*{x}^1' in reduced for x in goal), i)
        rows.append(dict(id=i, group=group, name=name, key=f'sys{i:03d}_{group}_{name}',
                         row_sha256=sha(text.encode()), variables=variables, characteristic=int(p),
                         equations=eq, goal=goal))
    return a, rows


def put(row, family, proofs, **extra):
    need('family' not in row and proofs, row['id'])
    row.update(family=family, proofs=proofs, **extra)


def match(r, claim):
    for key in ('id', 'row_sha256', 'variables', 'characteristic', 'equations'):
        need(claim[key] == r[key], (r['id'], key))
    need(claim.get('goal', claim.get('target')) == r['goal'], r['id'])


def crosswalks(v, rows, ch, archive):
    transfer = load(v, 'TransferIndex').inspect(v.parent)
    sources = read(v/'TransferIndex/Evidence/Sources.json')['modules']
    for c in transfer['systems']:
        r, m = rows[c['id']], c['module']
        match(r, c)
        need(r['key'] == c['key'], m)
        entry = ch.endpoint(m, c['theorem'])
        need(entry['sha256'] == sources[m]['source'] and entry['line'] == c['theorem_line'], m)
        put(r, 'TransferIndex', [entry])
    index, src, _ = load(v, 'ExtraIndex').inspect(v.parent)
    for tag, claims in index['claims'].items():
        r, proofs = rows[int(tag)], []
        for c in claims:
            match(r, c)
            need((c['group'], c['name']) == (r['group'], r['name']), tag)
            m, name = c['module'], c['theorem']
            member = 'src/' + m.replace('.', '/') + '.lean'
            history = index['records'][m.split('.')[-1]]
            need(history['files'][member] == sha(src[m]) == index['sources'][m], m)
            need(line_of(src[m].decode(), name) == c['terminal_line'], name)
            proofs.append(dict(theorem=name, module=m, source='ExtraIndex/History.zip', member=member,
                               line=c['terminal_line'], sha256=sha(src[m]), object=history['object_sha256']))
        if r['id'] in ARCHIVED:
            put(r, 'ExtraIndex', proofs)
            continue
        # Merged public modules have different filenames and imports.
        # Compare the decoded literal inputs and actual terminal proofs.
        need(len(proofs) == 1 and r['goal'] == '1', tag)
        last = ch.m['claims'][name]['module']
        first = last+'Unit00' if last+'Unit00' in ch.m['modules'] else last
        literals(r, archive, ch.finite, ch.text(first), r['key']+'_orig', 64, c['fuel'])
        marker = 'theorem '+name.split('.')[-1]+' '
        old = ' '.join(src[m].decode().split())
        terminal = marker + old.split(marker)[1].split('#print')[0]
        need(terminal in ' '.join(ch.text(last).split()), name)
        put(r, 'ExtraIndex', [ch.endpoint(last, name)], history=proofs, inputs=ch.record(first)['source'])
    finite = Local(v, 'Finite', ch.finite)
    cases, _ = ch.finite.inspect(v.parent)
    for c in cases['cases']:
        r = rows[c['index']]
        need(list(c['goals']) == [r['goal']], r['id'])
        put(r, 'Finite', [finite.endpoint(c['endpoint_module'], c['goals']['1'])],
            inputs=source('Finite', c['original_module']))


def jobs(v, rows, archive, f):
    for family in ('Finite', 'Large', 'Wide', 'Split'):
        folder = family + 'Receipts'
        index = read(v/folder/'Index.json')
        for tag, meta in index['jobs'].items():
            r = rows[int(tag)]
            orig = ('Large' if tag == '252' else 'Wide') if family == 'Split' else family
            base = orig + 'Jobs'
            plan = (v/base/'Plan.json').read_bytes()
            need(sha(plan) == meta.get('plan', index.get('plan')), tag)
            data = json.loads(plan)
            case = data['jobs'][tag]
            names = list(case['goals'].values())
            need(data['archive'] == ORIGINAL and case['index'] == r['id'] and
                 meta['inputs'] == r['row_sha256'] and list(case['goals']) == list(r['goal']) and
                 names == meta.get('claims', [meta.get('claim')]), tag)
            path = folder + '/Evidence/' + tag + ('.b64' if family == 'Split' else '/Receipt.txt')
            b = packet((v/path).read_bytes(), meta['receipt'], names)
            ident = b.get('identity', b)
            need(ident['case'] == tag and ident['plan'] == sha(plan) and len(b['objects']) == meta['modules']
                 and b.get('goals', b.get('goal')) == (names[0] if family == 'Finite' else names), tag)
            m, last = case['original_module'], case['endpoint_module']
            remote(v, base, m, b, [], path, meta['receipt'])
            proofs = remote(v, base, last, b, names, path, meta['receipt'])
            inputs = source(base, m)
            f.compare_equations(case, archive, (v/inputs).read_text('utf8'), (v/source(base, last)).read_text('utf8'))
            put(r, folder, proofs, inputs=inputs)
    r = rows[177]
    meta = read(v/'LinkedReceipts/Index.json')['177']
    path = 'LinkedReceipts/Evidence/177.b64'
    name = meta['theorem']
    b = packet((v/path).read_bytes(), LINK177, [name])
    parent = read(v/'SplitReceipts/Index.json')['jobs']['177']
    need(b['identity']['parent'] == parent and meta['parent'] == parent['receipt'] and
         meta['uses'][1:] == [e['theorem'] for e in r['proofs']], 'link 177')
    uses = re.findall(r'(?m)^USES ' + re.escape(name) + r' (\S+)$', b['logs']['Inspect.log']['text'])
    need(uses == meta['uses'], name)
    r['additional'] = remote(v, 'LinkedEnds', 'FirstResidue177End', b, [name], path, LINK177)
    text = (v/r['additional'][0]['source']).read_text('utf8')
    need('u∈orig.take 11' in text and 'x 0=0 ∧ x 1=0 ∧ x 7=0 ∧ x 9=0 ∧ x 10=0' in text, name)


def literals(r, archive, f, text, key, bits=64, fuel=2502):
    v, p = r['variables'], r['characteristic']
    expected = [f.parse_row(t, v, p) for t in archive[r['id']][2].split('\n', 2)[2].split(',') if t.strip()]
    matches = re.findall(r'(?m)^def ' + key + r' : List ℕ := \[([^\]]*)\]', text)
    need(len(matches) == 1, key)
    words = [w.strip() for w in matches[0].split(',')]
    need(expected == [f.decode(int(w, 16), len(v), p, fuel, bits) for w in words], key)
    return words


def standalone(v, rows, archive, f):
    for i, folder, base in [(19, 'Compact019Receipts', 'Compact019Receipts'),
                            (193, 'Short193Receipts', 'Short193')]:
        r, q = rows[i], read(v/folder/'Index.json')
        path = folder + ('/all.b64' if i == 19 else '/Receipt.b64')
        digest = q['receipt_sha256']
        names = q.get('goals', [q.get('goal')])
        b = packet((v/path).read_bytes(), digest, names)
        need(int(q['case']) == i and q['characteristic'] == r['characteristic'] and
             q.get('row_sha256', q.get('original_sha256')) == r['row_sha256'] and
             q.get('generators', q.get('rows')) == r['equations'] and
             q['modules'] == len(b['objects']) and q['plan'] == b['identity']['plan'], i)
        mod = f'NW{i:03d}T'
        inputs = source(base, mod + '.Prepare')
        remote(v, base, mod + '.Prepare', b, [], path, digest)
        proofs = remote(v, base, mod + '.Final', b, names, path, digest)
        orig = (v/inputs).read_text('utf8')
        stmt = (v/proofs[0]['source']).read_text('utf8')
        if i == 19:
            need(q['variables'] == r['variables'] and
                 '(1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ Ideal.span {g | ∃ t ∈ ReviewCut.orig, '
                 'g = spolyToMvPoly 31 10 (unpackSPoly 2502 t)} :=' in ' '.join(stmt.split()), names)
            literals(r, archive, f, orig, 'orig', 80)
            put(r, folder, proofs, inputs=inputs)
        else:
            need(names == b['goals'] and len(names) == 6 and 'u ∈ Review193.orig.take 11' in stmt and
                 'x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0' in stmt, names)
            case = dict(r, index=i, prime=31, generators=21, endpoint_module=mod+'.Final', word_bits=80,
                        fuel=2502, goals=dict(zip(r['goal'], names[:4], strict=True)))
            f.compare_equations(case, archive, orig, stmt.replace('Review193.orig', 'orig'))
            put(r, folder, proofs[:4], inputs=inputs, additional=proofs[4:])
    r, base = rows[185], 'Octic185Receipts'
    q, inventory = read(v/base/'Index.json'), (v/base/'Sources.json').read_bytes()
    m, path, digest = json.loads(inventory), base + '/Receipt.b64', q['sha256']
    names = m['goals']
    b = packet((v/path).read_bytes(), digest, names)
    need(q['system'] == m['system'] == 185 and q['input'] == sha(inventory) == b['identity']['manifest']
         and m['field'] == r['characteristic'] and m['variables'] == r['variables'] and
         m['input'] == r['row_sha256'] and m['archive'] == ORIGINAL and
         q['endpoints'] == b['claims'] and sorted(q['endpoints']) == names, base)
    def end(mod, goals):
        return remote(v, base, 'BReflection.OcticDirect' + mod, b, goals, path, digest)
    end('Shared', [])
    inputs = source(base, 'BReflection.OcticDirectShared')
    need(m['words'] == literals(r, archive, f, (v/inputs).read_text('utf8'), 'qDirectOrig', 80, 512), base)
    proofs = end('RequiredTargets', names[-1:])
    stmt = (v/proofs[0]['source']).read_text('utf8')
    targets = ','.join(f'[({32**r["variables"].index(x)},1)]' for x in r['goal'])
    need('[' + targets + ']' in stmt and '∀ tc ∈ ' + r['key'] + '_targets' in stmt and
         '∃ raw ∈ qDirectOrig' in stmt and 'spolyToMvPoly 10007 11 (unpackSPoly 512 raw)' in stmt, base)
    put(r, base, proofs, inputs=inputs, additional=end('Final', names[:2]))


def chapter(ch, rows, archive):
    f = ch.finite
    for i in (103, 111, 122, 128, 134, 144):
        mod, r = f'FirstNinthPK{i}.', rows[i]
        name = BR + f'Ninth.Direct{i}.' + r['key'] + '_unit_ideal'
        case = dict(r, index=i, prime=31, generators=r['equations'], fuel=512, word_bits=64,
                    goals={'1': name}, endpoint_module=mod+'Final')
        f.compare_equations(case, archive, ch.text(mod+'Original'), ch.text(mod+'Final'))
        put(r, 'Chapter03', [ch.endpoint(mod+'Final', name)], inputs=source('Chapter03', mod+'Original'))

    requirements = 'SecondPoleLinkPeakDirectionRequirements'
    text = ch.text(requirements)
    need('∀ {K : Type} [Field K] [Algebra (ZMod 31) K] (x : ℕ→K),' in text and
         '(∀ u∈rows, evalSPoly n x (unpackSPoly fuel u)=0) → False' in text, requirements)
    fields = re.findall(r'(?m)^  e(\d+) : Need\1$', text)
    need(len(fields) == len(set(fields)) == 29, 'Boundary')
    ids = list(map(int, fields))
    for i in ids:
        r = rows[i]
        match = re.search(rf'abbrev Need{i} := excludes (\d+) (\d+) orig{i}\b', text)
        need(match and int(match[1]) == len(r['variables']) and r['characteristic'] == 31, i)
        literals(r, archive, f, text, 'orig'+str(i), 64, int(match[2]))
    for key, bits in [('rows', 64), ('packedRows', 80)]:
        literals(rows[195], archive, f, ch.text('Bndry195.Original'), key, bits)
    need('theorem unit : (1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ Ideal.span '
         '{g | ∃ raw ∈ rows, g=spolyToMvPoly 31 7 (unpackSPoly 2502 raw)} :=' in
         ' '.join(ch.text('Bndry195.Unit').split()), 195)
    need('theorem true195 : Need195 :=' in ch.text('Bndry195.Final') and
         'orig195 = MultiplicationBudget.BReflection.Bndry195.rows := rfl' in ch.text('Bndry195.Final'), 195)
    put(rows[195], 'Chapter03', [ch.endpoint('Bndry195.Unit', BR+'Bndry195.unit')],
        additional=[ch.endpoint('Bndry195.Final', PENDING+'true195')], inputs=source('Chapter03', requirements))

    def pending(mod, name):
        return ch.endpoint('SecondActualBoundary'+mod, PENDING+name)
    def check(mod, fragment):
        need(fragment in ' '.join(ch.text('SecondActualBoundary'+mod).split()), fragment)
    for i in ids:
        if i in FIVE:
            continue
        check('Certified', f'e{i} := true{i}')
        if i == 195:
            continue
        mod = {'ExtraIndex': 'Small', 'Finite': 'Direct', 'FiniteReceipts': 'Thin',
               'WideReceipts': 'Wide', 'SplitReceipts': 'Wide'}[rows[i]['family']]
        sys = rows[i]['proofs'][0]['theorem'].removeprefix(BR)
        call = (f'from_wide (before:=TransferWide.System{i}.orig) (by decide +kernel)'
                if mod == 'Wide' else 'from_unit')
        check(mod, f'theorem true{i} : Need{i} := by exact {call} {sys}')
        rows[i]['additional'] = [pending(mod, f'true{i}')]
    check('Ideal', '(h : excludes n fuel rows) : (1 : MvPolynomial (Fin n) (ZMod 31)) ∈ rawIdeal 31 n fuel rows')
    check('Certified', 'theorem certificate : Boundary where')
    for i in FIVE:
        r, sys = rows[i], rows[i]['key']+'_unit_ideal'
        check('Five', f'theorem derive{i} (cb : Need272) (cr : Need275) : Need{i} :=')
        formula = f'Common.derive{i} true272 true275'
        check('Certified', f'e{i} := {formula}')
        check('Original', f'theorem true{i} : Need{i} := {formula}')
        check('Original', f'theorem {sys} : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ '
                          f'rawIdeal 31 10 2502 orig{i} := unit_of_excludes true{i}')
        put(r, 'Chapter03', [pending('Original', sys)], inputs=source('Chapter03', requirements),
            additional=[pending('Original', f'true{i}'), pending('Five', f'Common.derive{i}')],
            uses=[272, 275])
    return dict(systems=ids, requirements=ch.record(requirements), unit_of_excludes=pending('Ideal', 'unit_of_excludes'),
                certificate=pending('Certified', 'certificate'))


def extra13(v, rows):
    path = 'Extra13Receipts/Receipt.b64'
    driver = load(v, 'Extra13', 'run13.py')
    inputs = driver.prepare(v.parent)
    plan = inputs[2]
    driver.check_map((v/'Extra13/SourceMap.json').read_bytes(), plan)
    report = read(v/'Extra13Receipts/Report.json')
    digest = report['receipt']
    need(digest == 'd835e4fe027831a9a8478c78ff4caaa0ef0ff58b45b015f236c0effbabf1bf13' and
         sha((v/'Extra13Receipts/Report.json').read_bytes()) ==
         '8c25d31509b18bd31df6ea3033b399ae91a059e3141621f8ee5cd3cab1f73cf6', 'Extra13 digests')
    raw = (v/path).read_bytes()
    need(report == driver.check_record(inputs, raw, digest), 'Extra13 report')
    need(sorted(map(int, report['systems'])) == list(ARCHIVED), 'Extra13 inventory')
    objects = inputs[1][0].unpack(raw)['objects']
    for i in ARCHIVED:
        r = rows[i]
        r['history'] = r['proofs']
        items = []
        for old in r['history']:
            mod = old['module']
            obj = objects[mod]
            need(old['theorem'] in plan['sources'][mod]['goals'] and obj['source'] == old['sha256'], mod)
            # Retain the archive member and original line, and identify the fresh object separately.
            items.append(dict(old, object=obj['object'], receipt=path, receipt_sha256=digest))
        r['proofs'] = items


def validate(rows):
    need([r['id'] for r in rows] == list(range(335)), 'index order')
    need(Counter(r['family'] for r in rows) == dict(TransferIndex=265, ExtraIndex=36, Finite=6,
         FiniteReceipts=5, LargeReceipts=1, SplitReceipts=4, WideReceipts=3, Compact019Receipts=1,
         Short193Receipts=1, Octic185Receipts=1, Chapter03=12), 'source counts')
    for r in rows:
        i, g, family = r['id'], r['goal'], r['family']
        key = f'sys{i:03d}_{r["group"]}_{r["name"]}'
        need(key == r['key'] and g == ('afsnm' if i in OCTIC else 'bwgr' if i == 193 else '1'), i)
        if i in (177, 193):
            expected = [key+'_ideal_'+x for x in g]
        elif i == 195:
            expected = ['unit']
        else:
            expected = [key + ('_unit_ideal' if g == '1' else '_dir_ideal')]
        if 157 <= i <= 162:
            expected = (expected if i in (158, 162) else []) + [f'family157_{i}_unit_ideal']
        need([e['theorem'].split('.')[-1] for e in r['proofs']] == expected, key)
        need(r.get('uses', []) == ([272, 275] if i in FIVE else []), key)
        need(('history' in r) == (family == 'ExtraIndex'), key)
        if i in FIVE:
            named = [PENDING+f'true{i}', PENDING+f'Common.derive{i}']
            need([e['theorem'] for e in r['additional']] == named and
                 all('audit' in e and 'kernel' in e for e in r['additional']), key)
        if family == 'ExtraIndex':
            need([e['theorem'] for e in r['history']] == [e['theorem'] for e in r['proofs']], key)
        for e in r['proofs']:
            need(('member' in e) == (i in ARCHIVED) and
                 ('receipt' in e) == (i in ARCHIVED or family.endswith('Receipts')) and
                 ('kernel' in e and 'audit' in e) == (i not in ARCHIVED and not family.endswith('Receipts')), key)


def build(repo):
    v = repo/'MonographV2'
    a, rows = original((repo/ARCHIVE).read_bytes())
    f = load(v, 'Finite')
    chapter3 = Local(v, 'Chapter03', f)
    crosswalks(v, rows, chapter3, a)
    jobs(v, rows, a, f)
    standalone(v, rows, a, f)
    links = chapter(chapter3, rows, a)
    extra13(v, rows)
    validate(rows)
    for r in rows:
        if 'inputs' in r:
            r['inputs_sha256'] = sha((v/r['inputs']).read_bytes())
        r['targets'] = list(r['goal'])
        r['evidence'] = 'receipt' if 'receipt' in r['proofs'][0] else 'audit and replay'
    return dict(archive=ARCHIVE, sha256=ORIGINAL, systems=rows, boundary=links,
                counts=dict(systems=len(rows), equations=sum(r['equations'] for r in rows),
                            goals=Counter(r['goal'] for r in rows), families=Counter(r['family'] for r in rows)))


def table(data):
    lines = ['# ReviewB systems in archive order', '',
             '[Scope and verification](README.md) · [Full names and digests](Index.json) · '
             '[Equations](../../Monograph/ABC/ReviewB/bases.json.xz)', '',
             'Targets are separate ideal memberships over the indicated prime field. '
             'Each link in the system column opens the source or its archive. '
             'Each archive link includes its member name and line number.', '',
             'ID | Group | System | Prime | Variables | Rows | Targets | Evidence',
             '--- | --- | --- | ---: | --- | ---: | --- | ---']
    for r in data['systems']:
        e = r['proofs'][0]
        url = e['source']
        note = ''
        if 'member' in e:
            note = f" · {e['member'].split('/')[-1]} L{e['line']}"
        else:
            url += '#L' + str(e['line'])
        if 'receipt' in e:
            ref = f"[{e['receipt'].split('/')[0]}](../{e['receipt']})"
        else:
            ref = f"[kernel](../{e['kernel']}) · [audit](../{e['audit']})"
        if r.get('uses'):
            ref += ' · 272 + 275'
        if r['id'] == 177:
            ref += ' · [11 rows](../LinkedReceipts/Evidence/177.b64)'
        lines.append(' | '.join([f"{r['id']:03d}", r['group'].removeprefix('reflection_'),
                     f"[{r['name']}](../{url}){note}", str(r['characteristic']), ','.join(r['variables']),
                     str(r['equations']), ','.join(r['goal']), ref]))
    return '\n'.join(lines) + '\n'


def render(data):
    return {'Index.json': (json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True)+'\n').encode(),
            'Register.md': table(data).encode()}


def verify(data, folder=HERE):
    for name, content in render(data).items():
        need((folder/name).read_bytes() == content, name)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=HERE.parents[1])
    p.add_argument('--write', action='store_true', help='regenerate the two derived files')
    args = p.parse_args()
    result = build(args.repo.resolve())
    if args.write:
        for file, body in render(result).items():
            (HERE/file).write_bytes(body)
    verify(result)
    print('ReviewB 000-334 matched. 328 unit ideals, 7 coordinate lists. '
          '335 with named replay records. No new Lean runs.')
