"""Extract an import-level porting order from the historical Git objects."""
import argparse
from functools import lru_cache
from graphlib import TopologicalSorter
import re
import sys

sys.dont_write_bytecode = True
from source_index import HERE, PINS, git, read_blobs, tree

TARGETS = {
    '01-30': 'Degree30Result',
    '01-31': 'MultiplicationDegree31Border',
    '01-D': 'MultiplicationDichotomy',
    '01-E/Z': 'Degree31AmbientClosure',
    '01-T': 'Taylor32Cost',
    '01-ABC': 'MultiplicationClassifyResult',
    '01-J': 'MultiplicationRank32Open',
}


def report():
    roots = {git('rev-parse', sha + ':MatrixFormal').decode().strip() for _, sha in PINS.values()}
    if len(roots) != 1:
        raise SystemExit('MatrixFormal versions diverged, review ports separately')
    modules = {path[13:-5].replace('/', '.'): oid
               for path, mode, kind, oid in tree(PINS['R'][1])
               if path.startswith('MatrixFormal/') and path.endswith('.lean') and kind == 'blob'}
    lines = dict(read_blobs(set(modules.values())))
    graph = {}
    for name, oid in sorted(modules.items()):
        deps = []
        for line in lines[oid]:
            match = re.match(r'^\s*(?:public\s+)?import\s+([\w.]+)', line)
            if match and match[1].startswith(('MatrixCertificates.', 'MatrixFormal.')):
                if match[1] not in modules:
                    raise SystemExit('missing local import ' + match[1])
                deps.append(match[1])
        graph[name] = sorted(set(deps))
    order = list(TopologicalSorter(graph).static_order())

    @lru_cache(maxsize=None)
    def dependencies(name):
        return {name}.union(*(dependencies(item) for item in graph[name]))

    needed = {key: dependencies('MatrixCertificates.' + name) for key, name in TARGETS.items()}
    selected = set().union(*needed.values())
    out = ['# 旧工程的导入顺序', '', '四个固定提交共享 MatrixFormal 子树 ' + roots.pop() + '。',
           '由 legacy_deps.py 读取 Git 对象，按行首 import 提取本地模块边。'
           '顺序只反映导入关系，未核对实际内核依赖。当前选择下表 7 个出口，其余文件仍保留在四树索引中。', '',
           '|编号|出口，省略 MatrixCertificates 前缀|依赖闭包含自身|',
           '|---|---|---:|']
    for key, name in TARGETS.items():
        out.append(f'|{key}|{name}|{len(needed[key])}|')
    out.extend(['', f'共 {len(selected)} 个不同模块。先按下表处理直接依赖为空的行。'
                '这里不列 Mathlib 以及 Lean 的标准库。', '',
                '|模块|直接本地导入|依赖此模块的所选出口（含自身）|', '|---|---|---|'])
    for name in order:
        if name in selected:
            refs = ', '.join(key for key, closure in needed.items() if name in closure)
            out.append(f'|{name}|{", ".join(graph[name]) or "—"}|{refs}|')
    return '\n'.join(out) + '\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    opts = parser.parse_args()
    summary = report()
    dest = HERE / 'LEGACY_IMPORTS.md'
    if opts.check:
        if dest.read_text(encoding='utf-8') != summary:
            raise SystemExit('legacy dependency graph mismatch')
        print('Verified legacy graph against four pinned Git trees.')
    else:
        dest.write_bytes(summary.encode())
