# 旧工程的导入顺序

四个固定提交共享 MatrixFormal 子树 6e996dd0fe31e449994d1fc7e078f471beb252dc。
由 legacy_deps.py 读取 Git 对象，按行首 import 提取本地模块边。顺序只反映导入关系，未核对实际内核依赖。当前选择下表 7 个出口，其余文件仍保留在四树索引中。

|编号|出口，省略 MatrixCertificates 前缀|依赖闭包含自身|
|---|---|---:|
|01-30|Degree30Result|53|
|01-31|MultiplicationDegree31Border|75|
|01-D|MultiplicationDichotomy|60|
|01-E/Z|Degree31AmbientClosure|81|
|01-T|Taylor32Cost|36|
|01-ABC|MultiplicationClassifyResult|81|
|01-J|MultiplicationRank32Open|11|

共 114 个不同模块。先按下表处理直接依赖为空的行。这里不列 Mathlib 以及 Lean 的标准库。

|模块|直接本地导入|依赖此模块的所选出口（含自身）|
|---|---|---|
|MatrixCertificates.MultiplicationThirty|—|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.Degree30Tools|—|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.Interval|—|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationChart|—|01-31, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.MultiplicationChartDimension|—|01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationDegree|—|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.MultiplicationPivotCount|—|01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRel|MatrixCertificates.MultiplicationThirty|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.IntervalBounds|MatrixCertificates.Degree30Tools, MatrixCertificates.Interval|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationThirtyData|MatrixCertificates.Interval|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationLocal|MatrixCertificates.MultiplicationChart|01-31, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.MultiplicationChartDiscard|MatrixCertificates.MultiplicationChartDimension|01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationScaling|MatrixCertificates.MultiplicationDegree|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.IntervalRoot|MatrixCertificates.IntervalBounds|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationThirtyBounds0|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyData|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyBounds1|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyData|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyBounds2|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyData|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyBounds3|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyData|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyModel|MatrixCertificates.MultiplicationThirtyData, MatrixCertificates.MultiplicationThirtyRel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationRank32Model|MatrixCertificates.MultiplicationLocal|01-31, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.MultiplicationHighStrip|MatrixCertificates.MultiplicationChartDiscard|01-ABC|
|MatrixCertificates.Degree30Membership|MatrixCertificates.MultiplicationScaling, MatrixCertificates.MultiplicationThirty|01-30, 01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationLower|MatrixCertificates.MultiplicationScaling|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationNormalizedFactors|MatrixCertificates.MultiplicationPivotCount, MatrixCertificates.MultiplicationScaling|01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationThirtyBounds|MatrixCertificates.MultiplicationThirtyBounds0, MatrixCertificates.MultiplicationThirtyBounds1, MatrixCertificates.MultiplicationThirtyBounds2, MatrixCertificates.MultiplicationThirtyBounds3|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRoot|MatrixCertificates.IntervalRoot, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R00|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R01|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R02|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R03|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R04|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R05|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R06|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R07|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R08|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R09|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R10|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R11|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R12|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R13|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R14|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R15|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R16|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R17|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R18|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R19|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R20|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R21|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R22|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R23|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R24|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R25|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R26|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R27|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R28|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R29|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationThirtyRows.R30|MatrixCertificates.IntervalBounds, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationRank32Cert16|MatrixCertificates.MultiplicationRank32Model|01-E/Z, 01-J|
|MatrixCertificates.MultiplicationRank32Cert20|MatrixCertificates.MultiplicationRank32Model|01-E/Z, 01-J|
|MatrixCertificates.MultiplicationRank32Cert24|MatrixCertificates.MultiplicationRank32Model|01-E/Z, 01-J|
|MatrixCertificates.MultiplicationRank32Coefficients|MatrixCertificates.MultiplicationRank32Model|01-31, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.Degree30Conclusion|MatrixCertificates.Degree30Membership, MatrixCertificates.MultiplicationThirtyModel|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationSymbolicCharts|MatrixCertificates.MultiplicationChartDimension, MatrixCertificates.MultiplicationNormalizedFactors|01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationUpperDegrees|MatrixCertificates.MultiplicationNormalizedFactors|01-31, 01-D, 01-E/Z, 01-T, 01-ABC|
|MatrixCertificates.MultiplicationThirtyChecked|MatrixCertificates.MultiplicationThirtyRows.R00, MatrixCertificates.MultiplicationThirtyRows.R01, MatrixCertificates.MultiplicationThirtyRows.R02, MatrixCertificates.MultiplicationThirtyRows.R03, MatrixCertificates.MultiplicationThirtyRows.R04, MatrixCertificates.MultiplicationThirtyRows.R05, MatrixCertificates.MultiplicationThirtyRows.R06, MatrixCertificates.MultiplicationThirtyRows.R07, MatrixCertificates.MultiplicationThirtyRows.R08, MatrixCertificates.MultiplicationThirtyRows.R09, MatrixCertificates.MultiplicationThirtyRows.R10, MatrixCertificates.MultiplicationThirtyRows.R11, MatrixCertificates.MultiplicationThirtyRows.R12, MatrixCertificates.MultiplicationThirtyRows.R13, MatrixCertificates.MultiplicationThirtyRows.R14, MatrixCertificates.MultiplicationThirtyRows.R15, MatrixCertificates.MultiplicationThirtyRows.R16, MatrixCertificates.MultiplicationThirtyRows.R17, MatrixCertificates.MultiplicationThirtyRows.R18, MatrixCertificates.MultiplicationThirtyRows.R19, MatrixCertificates.MultiplicationThirtyRows.R20, MatrixCertificates.MultiplicationThirtyRows.R21, MatrixCertificates.MultiplicationThirtyRows.R22, MatrixCertificates.MultiplicationThirtyRows.R23, MatrixCertificates.MultiplicationThirtyRows.R24, MatrixCertificates.MultiplicationThirtyRows.R25, MatrixCertificates.MultiplicationThirtyRows.R26, MatrixCertificates.MultiplicationThirtyRows.R27, MatrixCertificates.MultiplicationThirtyRows.R28, MatrixCertificates.MultiplicationThirtyRows.R29, MatrixCertificates.MultiplicationThirtyRows.R30|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.MultiplicationRank32Membership|MatrixCertificates.MultiplicationRank32Coefficients, MatrixCertificates.MultiplicationScaling|01-31, 01-E/Z, 01-T, 01-ABC, 01-J|
|MatrixCertificates.MultiplicationDualEight|MatrixCertificates.MultiplicationHighStrip, MatrixCertificates.MultiplicationNormalizedFactors, MatrixCertificates.MultiplicationSymbolicCharts|01-ABC|
|MatrixCertificates.MultiplicationSparseGate|MatrixCertificates.MultiplicationUpperDegrees|01-ABC|
|MatrixCertificates.MultiplicationUpper|MatrixCertificates.MultiplicationSymbolicCharts, MatrixCertificates.MultiplicationUpperDegrees|01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.Taylor32Five|MatrixCertificates.MultiplicationUpperDegrees|01-T|
|MatrixCertificates.MultiplicationThirtyCertified|MatrixCertificates.MultiplicationThirtyBounds, MatrixCertificates.MultiplicationThirtyChecked, MatrixCertificates.MultiplicationThirtyRoot|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.Degree32CubicChart|MatrixCertificates.Degree30Membership, MatrixCertificates.IntervalRoot, MatrixCertificates.MultiplicationRank32Membership|01-31, 01-E/Z, 01-T|
|MatrixCertificates.MultiplicationRank32Open|MatrixCertificates.MultiplicationRank32Cert16, MatrixCertificates.MultiplicationRank32Cert20, MatrixCertificates.MultiplicationRank32Cert24, MatrixCertificates.MultiplicationRank32Membership|01-E/Z, 01-J|
|MatrixCertificates.MultiplicationSparseSymbolic|MatrixCertificates.MultiplicationSparseGate, MatrixCertificates.MultiplicationSymbolicCharts|01-ABC|
|MatrixCertificates.Degree30Result|MatrixCertificates.Degree30Conclusion, MatrixCertificates.MultiplicationLower, MatrixCertificates.MultiplicationThirtyCertified|01-30, 01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.Degree32CubicModel|MatrixCertificates.Degree32CubicChart|01-31, 01-E/Z, 01-T|
|MatrixCertificates.MultiplicationClassifyTree|MatrixCertificates.MultiplicationHighStrip, MatrixCertificates.MultiplicationRank32Membership, MatrixCertificates.MultiplicationSparseSymbolic|01-ABC|
|MatrixCertificates.Degree31Result|MatrixCertificates.Degree30Result|01-31, 01-E/Z|
|MatrixCertificates.MultiplicationDichotomy|MatrixCertificates.Degree30Result, MatrixCertificates.MultiplicationUpper|01-31, 01-D, 01-E/Z, 01-ABC|
|MatrixCertificates.Degree31BoundaryData|MatrixCertificates.Degree32CubicModel|01-31, 01-E/Z|
|MatrixCertificates.Degree32CubicData|MatrixCertificates.Degree32CubicModel|01-T|
|MatrixCertificates.Taylor32Data|MatrixCertificates.Degree32CubicModel|01-T|
|MatrixCertificates.MultiplicationOcticBasis|MatrixCertificates.MultiplicationClassifyTree|01-ABC|
|MatrixCertificates.MultiplicationSpecialGate|MatrixCertificates.MultiplicationClassifyTree|01-ABC|
|MatrixCertificates.Degree31BoundaryChecks0|MatrixCertificates.Degree31BoundaryData|01-31, 01-E/Z|
|MatrixCertificates.Degree31BoundaryChecks1|MatrixCertificates.Degree31BoundaryData|01-31, 01-E/Z|
|MatrixCertificates.Degree31BoundaryChecks2|MatrixCertificates.Degree31BoundaryData|01-31, 01-E/Z|
|MatrixCertificates.Degree31BoundaryChecks3|MatrixCertificates.Degree31BoundaryData|01-31, 01-E/Z|
|MatrixCertificates.Degree32CubicChecks0|MatrixCertificates.Degree32CubicData|01-T|
|MatrixCertificates.Degree32CubicChecks1|MatrixCertificates.Degree32CubicData|01-T|
|MatrixCertificates.Degree32CubicChecks2|MatrixCertificates.Degree32CubicData|01-T|
|MatrixCertificates.Degree32CubicChecks3|MatrixCertificates.Degree32CubicData|01-T|
|MatrixCertificates.Taylor32Checks0|MatrixCertificates.Taylor32Data|01-T|
|MatrixCertificates.Taylor32Checks1|MatrixCertificates.Taylor32Data|01-T|
|MatrixCertificates.Taylor32Checks2|MatrixCertificates.Taylor32Data|01-T|
|MatrixCertificates.Taylor32Checks3|MatrixCertificates.Taylor32Data|01-T|
|MatrixCertificates.Taylor32Target|MatrixCertificates.Taylor32Data|01-T|
|MatrixCertificates.MultiplicationOcticSection|MatrixCertificates.MultiplicationOcticBasis|01-ABC|
|MatrixCertificates.MultiplicationWordDepth|MatrixCertificates.MultiplicationOcticBasis|01-ABC|
|MatrixCertificates.MultiplicationSmallTrees|MatrixCertificates.MultiplicationSpecialGate|01-ABC|
|MatrixCertificates.Degree31BoundaryCube|MatrixCertificates.Degree31BoundaryChecks0, MatrixCertificates.Degree31BoundaryChecks1, MatrixCertificates.Degree31BoundaryChecks2, MatrixCertificates.Degree31BoundaryChecks3|01-31, 01-E/Z|
|MatrixCertificates.Degree32CubicResult|MatrixCertificates.Degree32CubicChecks0, MatrixCertificates.Degree32CubicChecks1, MatrixCertificates.Degree32CubicChecks2, MatrixCertificates.Degree32CubicChecks3|01-T|
|MatrixCertificates.Taylor32Cube|MatrixCertificates.Taylor32Checks0, MatrixCertificates.Taylor32Checks1, MatrixCertificates.Taylor32Checks2, MatrixCertificates.Taylor32Checks3|01-T|
|MatrixCertificates.Taylor32Root|MatrixCertificates.Degree30Membership, MatrixCertificates.Taylor32Target|01-T|
|MatrixCertificates.MultiplicationFinalists|MatrixCertificates.MultiplicationOcticSection|01-ABC|
|MatrixCertificates.MultiplicationDepthSafety|MatrixCertificates.MultiplicationWordDepth|01-ABC|
|MatrixCertificates.MultiplicationClassifyStart|MatrixCertificates.MultiplicationOcticBasis, MatrixCertificates.MultiplicationSmallTrees|01-ABC|
|MatrixCertificates.MultiplicationDegree31Border|MatrixCertificates.Degree31BoundaryCube, MatrixCertificates.Degree31Result, MatrixCertificates.MultiplicationDichotomy|01-31, 01-E/Z|
|MatrixCertificates.MultiplicationCubicTail|MatrixCertificates.Degree32CubicResult, MatrixCertificates.MultiplicationRank32Membership|01-T|
|MatrixCertificates.MultiplicationOcticComplete|MatrixCertificates.MultiplicationDepthSafety, MatrixCertificates.MultiplicationDualEight, MatrixCertificates.MultiplicationFinalists|01-ABC|
|MatrixCertificates.Degree31AmbientClosure|MatrixCertificates.MultiplicationChartDiscard, MatrixCertificates.MultiplicationDegree31Border, MatrixCertificates.MultiplicationRank32Open|01-E/Z|
|MatrixCertificates.Taylor32Result|MatrixCertificates.MultiplicationCubicTail, MatrixCertificates.Taylor32Cube, MatrixCertificates.Taylor32Target|01-T|
|MatrixCertificates.MultiplicationClassifyResult|MatrixCertificates.MultiplicationClassifyStart, MatrixCertificates.MultiplicationDichotomy, MatrixCertificates.MultiplicationOcticComplete|01-ABC|
|MatrixCertificates.Taylor32Cost|MatrixCertificates.Taylor32Five, MatrixCertificates.Taylor32Result, MatrixCertificates.Taylor32Root|01-T|
