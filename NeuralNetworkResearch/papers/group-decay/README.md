# Sharp weight decay for ReLU networks on finite multiplication tables

[Manuscript PDF](group-decay.pdf) · [LaTeX source](group-decay.tex) · [中文阅读指南](READING-GUIDE.zh-CN.md) · [Claim and evidence map](SCOPE.md)

This stand-alone candidate manuscript studies the fixed finite-width ReLU model of the [pinned MAIS A5 agenda](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A5/MAIS-A5.tex). It gives a sharp variational collapse threshold, classifies the groups and neurons attaining its universal bound, and analyzes critical norms and two normalized spectral events.

## Reproduce

From this directory, build and replay the finite identities with Python 3 and Tectonic 0.17.0.

```sh
python verify.py
tectonic -X compile group-decay.tex
```

The script uses exact arithmetic and Python's standard library. Its output is a finite arithmetic check. [SCOPE.md](SCOPE.md) lists the proof dependencies, Lean coverage of the normalized cross-entropy objective, and the research disclosure.

