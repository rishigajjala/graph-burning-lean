# The burning number of sufficiently large connected graphs

Every sufficiently large finite connected graph on $n$ vertices can be burned in at most $\lceil\sqrt n\rceil$ rounds. The threshold is existential.

- [Manuscript PDF](paper/graph-burning-sufficiently-large.pdf) and [LaTeX source](paper/graph-burning-sufficiently-large.tex)
- [Lean theorem](lean/GraphBurning.lean) and [build and audit instructions](lean/LEAN.md)

Build Lean from the repository root with `cd lean && lake --no-cache --wfail build`. Build the paper from the root with `cd paper && latexmk -pdf graph-burning-sufficiently-large.tex`.
