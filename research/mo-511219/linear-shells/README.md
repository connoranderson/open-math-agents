# A linear range of strict log-concavity for polygon triangulations

For a root triangulation $T$ of a convex $n$-gon, write $s_k(T)$ for the number of triangulations at flip distance $k$. Whenever $k\ge1$ and $1024\,k\le n-3$, the archive proves $s_{k-1}(T)s_{k+1}(T)<s_k(T)^2$. The shell polynomial $\sum_k s_k(T)z^k$ has no complex zero for $|z|\le 1/56$. Both statements apply to every root triangulation. [Mathematical proof](LinearShellProof.md) · [Exact Lean statements and axiom audits](LinearArchiveAudit.lean)

Sudharsan Rajendiran posed the original question. Manolosake proved eventual strictness for each fixed shell and a uniform cubic threshold. Holoiii supplied a quadratic sufficient threshold. Qingzhumengxiao's third-shell work gives further background on the earlier results. The present theorem gives an explicit linear range. [Original question](https://mathoverflow.net/questions/511219/is-the-distance-sequence-of-an-associahedron-log-concave) · [Holoiii's quadratic theorem](https://github.com/holoiii/open-math-agents/tree/c6403004215014182d4462f38c66ef62395c31b5/research/mo-511219-near-fan/sparse/quadratic_release) · [Third-shell paper](https://isitsolved.com/journal/2612.00723/strict-log-concavity-at-the-third-flip-distance-shell)

## Reproduce the proof

Use a built checkout of Google's `formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. The replay verifies all nine Lake package revisions, including Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. It checks the source inventory, builds the complete module graph, inspects the declarations' axioms, and reproduces the exact arithmetic output. [Source manifest](manifest.json) · [Module order](modules.txt) · [Rational arithmetic check](verify_linear_shell.py) · [Expected output](arithmetic.txt)

```sh
python3 replay.py /path/to/formal-conjectures --cache /path/to/linear-cache --receipt /path/to/linear-receipt.json
```

A previous fourth-shell replay can accelerate an independent build. Add `--reuse-cache /path/to/fourth-cache`. The script compares the compiler identity, source SHA-256, dependency keys and Lean-object digest before copying each matching object. It uses copy-on-write snapshots on supported filesystems. The fourth cache is read-only for this operation. The linear cache and receipt remain independent.
