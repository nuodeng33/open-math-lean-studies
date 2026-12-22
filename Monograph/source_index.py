"""Index immutable Git trees without changing refs or executing archived code."""
import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import io
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PINS = {
    'R': ('research/mf25-function-field-abc', '084c682fdabdd61b3dacb44b6bfecb195a22f322'),
    'F': ('formalization/structure-competition-lean', 'ef46547192ec4ab98e44eccaa0b099f2951e1455'),
    'S': ('codex/mf25-four-report-synthesis', 'ebd7f53001554bc0566b20fc881f3adabeaf2797'),
    'H': ('research/mf25-ac-real-image-chatgpt', '5d1e22d24a15cfa5b03854568dc8e5289ecc464f'),
}
AREAS = ('StructureCompetition/Lean/', 'StructureCompetition/', 'MatrixFormal/MatrixCertificates/',
         'MatrixFormal/', 'MultiplicationBudget/degree32/synthesis/',
         'MultiplicationBudget/degree32/function-field-abc/', 'MultiplicationBudget/degree32/',
         'MultiplicationBudget/general-degree/', 'MultiplicationBudget/')
LABEL = re.compile(r'^\s*(?:#{1,6}\s+|(?:\*\*)?(?:Theorem|Proposition|Lemma|Corollary|Conjecture|Claim|'
                   r'Result|Remark|Counterexample|Definition|定理|命题|引理|推论|猜想|结论|反例|定义|勘误)\b)', re.I)
DECL = re.compile(r'^\s*(?:@\[[^]]*\]\s*)?(?:(?:private|protected|noncomputable|local|public)\s+)*'
                  r'(theorem|lemma|def|example|instance|structure|class|abbrev|inductive|axiom|opaque|import)\s+')
RISK = re.compile(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b')
REVIEW = re.compile(r'撤回|撤销|错误|更正|勘误|修正|订正|失效|取代|作废|'
                    r'\b(withdrawn|retracted|supersed\w+|corrigendum|incorrect|discarded|erratum)\b', re.I)


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def tree(commit):
    for row in git('ls-tree', '-rz', '--full-tree', commit).split(b'\0'):
        if row:
            info, path = row.split(b'\t', 1)
            yield (path.decode(), *info.decode().split())


def read_blobs(ids):
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for oid in sorted(ids):
            proc.stdin.write((oid + '\n').encode())
            proc.stdin.flush()
            key, kind, length = proc.stdout.readline().split()
            if key.decode() != oid or kind != b'blob':
                raise ValueError(oid)
            data = proc.stdout.read(int(length))
            if proc.stdout.read(1) != b'\n' or len(data) != int(length):
                raise IOError(oid)
            yield oid, data.decode('utf-8-sig').splitlines()
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError('git cat-file failed')


def inventory():
    entries = defaultdict(str)
    summary = ['# 四个 Git 树的来源索引', '',
               '仅合并路径、模式、类型和对象号均相同的文件。其他范围包括其他研究及仓库元数据。', '',
               '|代号|分支|固定提交|树中条目|Markdown|Lean|', '|---|---|---|---:|---:|---:|']
    groups = defaultdict(Counter)
    for key, (branch, sha) in PINS.items():
        files = list(tree(sha))
        summary.append(f'|{key}|{branch}|{sha}|{len(files)}|'
                       f'{sum(x[0].endswith(".md") for x in files)}|{sum(x[0].endswith(".lean") for x in files)}|')
        for item in files:
            entries[item] += key
            group = next((p for p in AREAS if item[0].startswith(p)), '其他')
            groups[group][key] += 1
            if item[0].endswith('.lean'):
                groups[group][key + 'L'] += 1
    summary.extend(['', '每格列出条目数及其中的 Lean 文件数。子目录先匹配，各行互不重复。', '',
                    '|范围|R|F|S|H|', '|---|---:|---:|---:|---:|'])
    for area in (*AREAS, '其他'):
        count = groups[area]
        summary.append(f'|{area}|' + '|'.join(f'{count[k]} / {count[k + "L"]}' for k in PINS) + '|')
    files = [['id', 'snapshots', 'mode', 'kind', 'object', 'path']]
    anchors = [['id', 'line', 'kind', 'source_fragment']]
    risk = [['id', 'line', 'token']]
    docs = {oid for path, _, kind, oid in entries if kind == 'blob' and path.endswith(('.md', '.lean'))}
    contents = dict(read_blobs(docs))
    ids = set()
    for (path, mode, kind, oid), keys in sorted(entries.items()):
        key = sha256(f'{path}\0{mode}\0{kind}\0{oid}'.encode()).hexdigest()[:16]
        if key in ids:
            raise ValueError('index collision')
        ids.add(key)
        files.append([key, keys, mode, kind, oid, path])
        if not path.endswith(('.md', '.lean')) or kind != 'blob':
            continue
        lean = path.endswith('.lean')
        for i, line in enumerate(contents[oid], 1):
            if lean:
                tag = DECL.match(line)
                if tag:
                    anchors.append([key, i, tag[1], line.strip()[:140]])
                risk.extend([key, i, token] for token in sorted(set(RISK.findall(line))))
            else:
                if LABEL.match(line):
                    anchors.append([key, i, 'heading-or-label', line.strip()[:140]])
                if REVIEW.search(line):
                    anchors.append([key, i, 'review-candidate', line.strip()[:140]])
    summary.extend(['', '## 生成与核对', '',
                    '在仓库根目录用 Python 3.10+ 执行 `python Monograph/source_index.py --check`。'
                    '本地须已有表中的四个 Git 对象及各自的树和文件。', '',
                    '用 `--out <空目录>` 另存完整 TSV。按 id 从 files 关联到 anchors 和 risk，'
                    '按 snapshots 得到来源提交。使用 `git show <提交>:<路径>` 检查行号对应的完整原文。', '',
                    'anchors 是标题、结论标签、勘误线索、Lean 声明和导入的行首匹配。'
                    '片段截到 140 字符。risk 是 Lean 关键词初筛，可能命中注释或遗漏间接依赖。'
                    '未执行历史脚本，也未据此判定定理、证明或撤回状态。', '',
                    '|可重建文件|数据行|SHA-256（UTF-8，LF）|', '|---|---:|---|'])
    generated = {}
    for name, rows in [('files.tsv', files), ('anchors.tsv', anchors), ('risk.tsv', risk)]:
        out = io.StringIO()
        csv.writer(out, delimiter='\t', lineterminator='\n').writerows(rows)
        data = out.getvalue().encode()
        generated[name] = data
        summary.append(f'|{name}|{len(rows)-1}|{sha256(data).hexdigest()}|')
    return '\n'.join(summary) + '\n', generated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare pinned summary and index digests')
    parser.add_argument('--out', type=Path, help='new or empty directory for detailed indexes')
    parser.add_argument('--delta', help='compare the research pin to a locally available commit')
    opts = parser.parse_args()
    if opts.delta:
        new = git('rev-parse', '--verify', '--end-of-options', opts.delta + '^{commit}').decode().strip()
        print(git('diff', '--name-status', '-M', PINS['R'][1], new, '--').decode(), end='')
        return
    summary, data = inventory()
    dest = HERE / 'SOURCE_INDEX.md'
    if opts.check:
        if dest.read_text(encoding='utf-8') != summary:
            raise SystemExit('source summary or index digest mismatch')
        print('Verified all four source inventories and three TSV digests.')
    else:
        dest.write_bytes(summary.encode())
    if opts.out:
        opts.out.mkdir(parents=True, exist_ok=True)
        if any(opts.out.iterdir()):
            raise SystemExit('choose an empty --out directory')
        for name, body in data.items():
            (opts.out / name).write_bytes(body)


if __name__ == '__main__':
    main()
