# 形式化实测记录

本轮由 Grokbot 提交 ef465471 新建隔离工作树。十章尚未验收。先看 [命题台账](THEOREM_LEDGER.md)、[P2 分项表](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)、[ABC 清单](ABC/README.md)、[增量稿](RESEARCH_DELTA.zh.md)。

## WSL Ubuntu，2026-12-22，第四轮，P2 实际误差及适当商反例

- Lean 4.37.1，commit 6be762c4573d467cf3159beda61a8e74cc269a36。Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf，连同其他八个依赖核对实际 HEAD。
- 空项目构建目录，复用锁定外部包及 Mathlib 官方缓存。默认目标 StructureCompetition、Audit、MonographABC、Audit.AxiomsSymmetric。79 个本项目模块通过构建和逐文件 --trust=0。内核从各模块导入环境重放 79 项成功，未从空内核重放全部外部依赖。
- [逐文件原始公理清单](lean-audit.json) 中 P0、P1、P3、P2、ABC 分别 39、53、52、489、38 条，合计 671 条。仅含标准三公理的子集。数量含辅助引理和定义。P2 自动列举公开 theorem 和 lemma，其他组采用显式目标列表，仍需核对作者声明覆盖。独立第六章另有七条条件引理。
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
python3 verify.py --jobs 3 --replay --report /tmp/mf25-lean-audit.json
```

新增 P2 声明后先运行 python3 verify.py --generate，再检查模块名及命名空间，防止误漏。[独立审查](../StructureCompetition/Lean/Audit/REVIEW_EFFECTIVE_1_TO_N.zh.md) 复现的是 172 项 P2 快照。后续模块的独立审计、盲审和全书验收另行登记。脚本在构建前后核对源码哈希，检查依赖的已跟踪变动，并比对内核重放模块名与实际源文件名单。报告中的哈希依据 Git 的 LF 源文件。
