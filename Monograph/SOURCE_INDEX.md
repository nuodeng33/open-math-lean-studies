# 四个 Git 树的来源索引

仅合并路径、模式、类型和对象号均相同的文件。其他范围包括其他研究及仓库元数据。

|代号|分支|固定提交|树中条目|Markdown|Lean|
|---|---|---|---:|---:|---:|
|R|research/mf25-function-field-abc|084c682fdabdd61b3dacb44b6bfecb195a22f322|4630|1281|197|
|F|formalization/structure-competition-lean|ef46547192ec4ab98e44eccaa0b099f2951e1455|4467|1206|228|
|S|codex/mf25-four-report-synthesis|ebd7f53001554bc0566b20fc881f3adabeaf2797|1324|323|488|
|H|research/mf25-ac-real-image-chatgpt|5d1e22d24a15cfa5b03854568dc8e5289ecc464f|1047|242|393|

每格列出条目数及其中的 Lean 文件数。子目录先匹配，各行互不重复。

|范围|R|F|S|H|
|---|---:|---:|---:|---:|
|StructureCompetition/Lean/|0 / 0|47 / 31|0 / 0|0 / 0|
|StructureCompetition/|36 / 0|20 / 0|0 / 0|0 / 0|
|MatrixFormal/MatrixCertificates/|176 / 176|176 / 176|176 / 176|176 / 176|
|MatrixFormal/|17 / 12|17 / 12|17 / 12|17 / 12|
|MultiplicationBudget/degree32/synthesis/|0 / 0|0 / 0|1007 / 291|730 / 196|
|MultiplicationBudget/degree32/function-field-abc/|3446 / 0|3446 / 0|0 / 0|0 / 0|
|MultiplicationBudget/degree32/|65 / 2|65 / 2|65 / 2|65 / 2|
|MultiplicationBudget/general-degree/|829 / 0|635 / 0|0 / 0|0 / 0|
|MultiplicationBudget/|15 / 0|15 / 0|15 / 0|15 / 0|
|其他|46 / 7|46 / 7|44 / 7|44 / 7|

## 生成与核对

在仓库根目录用 Python 3.10+ 执行 `python Monograph/source_index.py --check`。本地须已有表中的四个 Git 对象及各自的树和文件。

用 `--out <空目录>` 另存完整 TSV。按 id 从 files 关联到 anchors 和 risk，按 snapshots 得到来源提交。使用 `git show <提交>:<路径>` 检查行号对应的完整原文。

anchors 是标题、结论标签、勘误线索、Lean 声明和导入的行首匹配。片段截到 140 字符。risk 是 Lean 关键词初筛，可能命中注释或遗漏间接依赖。未执行历史脚本，也未据此判定定理、证明或撤回状态。

|可重建文件|数据行|SHA-256（UTF-8，LF）|
|---|---:|---|
|files.tsv|5696|7d34aa2ac19b351d68ca690d18aa51f418434dc9b60a39bb3afc884a674ceb1b|
|anchors.tsv|16177|ec0b963329f056fd08ca489939c0c8f8b0b022a85e8393a70ac7853535a4ab92|
|risk.tsv|1|4abff530f706d1b86c18daf3b9a5c56889f3332e430fff77fc61c878ae87f275|
