# D01：L12b 所用外部比较的固定来源与纸面复核

**固定版本。** Davis 团队公开工作，源提交 `7ab4f7d8784064866316540d42d7ca482fd7b85b`。链接：[Opposite](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/opposite.md)、[Stieltjes](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/stieltjes.md)、[Signed](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/signed.md)、[Corner completion](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/audenaert-norm-compression/completion.md)。

**与本项目的接口。** [L12b](L12b-localized-lower.md) 的独立归约把窗口内的严格违例变成至多三列、梯度至多一列逐项非负的严格违例。逐项严格正蕴含逐项非负，因此可用 Opposite 的“至多一列两项均严格正”假设。该应用只排除 L12b 的近秩一窗口，不能用于任意有两个双正列的输入，也不给首左方向趋坐标轴时的统一半径。

**复核范围。** 独立审读了 Opposite 的列数约化、§4 的加权等距与零奇异值极限、Stieltjes §§2–3 的密度正性和压缩步骤，以及 Opposite 使用的 Signed / Corner 分支，包括驻点混合矩、补零和端点。未发现阻断上述应用的问题。这是对固定外部经典证明的纸面复核；不是本项目的原创定理，不是重新形式化或 Lean 回放，不声称一般 MI-01 已解决。
