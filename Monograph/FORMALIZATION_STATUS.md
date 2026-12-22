# 形式化实测记录

本轮由 Grokbot 提交 ef465471 新建隔离工作树。十章尚未验收。先看 [命题台账](THEOREM_LEDGER.md)、[P2 分项表](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)、[ABC 清单](ABC/README.md)、[增量稿](RESEARCH_DELTA.zh.md)。

## WSL Ubuntu，2026-12-22，第一轮

- Lean 4.37.1，commit 6be762c4573d467cf3159beda61a8e74cc269a36。Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf，连同其他八个依赖核对实际 HEAD。
- 空项目构建目录，复用锁定外部包及 Mathlib 官方缓存。默认目标 StructureCompetition、Audit、MonographABC、Audit.AxiomsSymmetric。45 个本项目模块通过构建和逐文件 --trust=0。内核从各模块导入环境重放 45 项成功，未从空内核重放全部外部依赖。
- [逐文件原始公理清单](lean-audit.json) 中 P0、P1、P3、P2、ABC 分别 39、53、52、157、38 条，合计 339 条。仅含标准三公理的子集。数量含辅助引理和定义。P2 自动列举公开 theorem 和 lemma，其他组采用显式目标列表，仍需核对作者声明覆盖。独立第六章另有七条条件引理。
- 四个固定 Git 树、旧工程依赖图、ABC 清单均已复算。全书其余材料未据此认定通过。

## 在新检出中复算

要求可读到 [四树索引](SOURCE_INDEX.md) 所列 Git 对象、Python 3.10+、指定 Lean 与 Lake。无 elan 时把指定版本 bin 放入 PATH。仅在新检出或专用副本内执行。

```sh
python3 Monograph/source_index.py --check
python3 Monograph/legacy_deps.py --check
python3 Monograph/ABC/inventory.py --check
python3 Monograph/Lean/check.py --lean lean
cd StructureCompetition/Lean
lake exe cache get
python3 verify.py --jobs 3 --report /tmp/mf25-lean-audit.json
LEAN_NUM_THREADS=2 lake env leanchecker -v StructureCompetition Audit MonographABC
```

新增 P2 声明后先运行 python3 verify.py --generate，再检查模块名及命名空间，防止误漏。全书独立盲审另行登记。
