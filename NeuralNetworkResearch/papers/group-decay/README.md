# Weight decay and selection of accurate ReLU circuits on finite multiplication tables

[Manuscript PDF](group-decay.pdf) · [LaTeX source](group-decay.tex) · [中文阅读指南](READING-GUIDE.zh-CN.md) · [Claim and evidence map](SCOPE.md)

This candidate manuscript studies the finite-width ReLU model in the [pinned MAIS A5 agenda](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A5/MAIS-A5.tex). It proves a sharp collapse threshold, classifies the extremizers of its universal bound, and gives the critical norm rate. At one common subcritical decay on $S_5$, two width-128 predictors classify every product correctly with positive margin and have different nonempty key sets. Every neuron is live at the full-width local minima, and each predictor attracts an open set under every complete Clarke trajectory. At a second decay, two attracting predictors realize the empirical candidate key sets with tied top scores.

## Reproduce

From this directory, use Python 3 and Tectonic 0.17.0.

~~~sh
python verify.py
python verify_task_improving_selection.py
tectonic -X compile group-decay.tex
~~~

The two standard-library scripts replay finite identities with exact arithmetic. [SCOPE.md](SCOPE.md) lists their coverage, the analytic arguments, and the boundaries of Lean verification.
