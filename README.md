# Code for *If the Tests Pass, Is the Algorithm Correct?*

From Binary Search to Dijkstra: Proving Programs Correct in Lean 4

All the code from *If the Tests Pass, Is the Algorithm Correct?* by Cole Ducade (Time & Compound Lab).

## Get the code

- Click the green **Code** button, then **Download ZIP**.
- Or with git: `git clone https://github.com/time-compound-lab/tests-pass-algorithm-correct-lean-en.git`

## Run it

Requirements: Lean 4 (install with elan; the version, 4.34.1, is set by lean-toolchain) and Mathlib v4.34.1 (fetched by lake exe cache get below). Appendix B shows how to install them.

Example:

```
lake exe cache get
lake build
```

## Layout

Each chapter is one file: `AlgoEn/Ch01.lean` is Chapter 1, `AlgoEn/Ch13.lean` is Chapter 13 (`Ch00.lean` is the Introduction). The code appears in the same order as in the book. If `lake build` succeeds, Lean has accepted the code of every chapter, and the `#eval` results match the book. To check one chapter, type `lake build AlgoEn.Ch05`. Code the book shows on purpose to produce an error or a warning is left out.

## License

MIT. Copy it, change it, use it.
