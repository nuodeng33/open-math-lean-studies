# 形式化实测记录

本轮由 Grokbot 提交 ef465471 新建隔离工作树。十章尚未验收。先看 [命题台账](THEOREM_LEDGER.md)、[P2 分项表](../StructureCompetition/Lean/Audit/STATUS_SYMMETRIC.md)、[ABC 清单](ABC/README.md)、[增量稿](RESEARCH_DELTA.zh.md)。

## WSL Ubuntu，2026-12-22，第六轮，P3 极大闭像与固定次数系数稳定性

- Lean 4.37.1，commit 6be762c4573d467cf3159beda61a8e74cc269a36。Mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf，连同其他八个依赖核对实际 HEAD。
- 空项目构建目录，复用锁定外部包及 Mathlib 官方缓存。默认目标 StructureCompetition、Audit、MonographABC，Audit 直接导入 AxiomsSymmetric 和 AxiomsExtensions。95 个本项目模块通过构建和逐文件 --trust=0。内核从各模块导入环境重放 95 项成功，未从空内核重放全部外部依赖。
- [逐文件原始公理清单](lean-audit.json) 中 P0、P1、P3 原审计、P2、ABC、P3 增量分别 39、53、52、498、38、105 条，合计 785 条。仅含标准三公理的子集。数量含辅助引理和定义。P2、P3 增量自动列举公开 theorem 和 lemma，其他组采用显式目标列表，仍需核对作者声明覆盖。独立第六章另有七条条件引理。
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

新增声明后按模块维护生成器，执行 python3 verify.py --generate，再检查模块和命名空间。[P2 盲审](../StructureCompetition/Lean/Audit/P2_BLIND_FINAL.zh.md) 复现的是 bd25ca5e 的 489 项快照。另外 9 项为盲审附录的推论和解析坐标补强。P3 分块审查见 [专题报告](../StructureCompetition/Lean/Audit/STATUS_BLOCKS.zh.md)。 P3 §2–3 见 [极大闭像](../StructureCompetition/Lean/Audit/MAXIMAL.zh.md) 与 [系数稳定性](../StructureCompetition/Lean/Audit/STATUS_COEFFICIENTS.zh.md)。 [P3 独立盲审](../StructureCompetition/Lean/Audit/P3_BLIND_FINAL.zh.md) 另行重建及重放了 36 个模块，记录了各组的语义边界，未将整章判为完成。
