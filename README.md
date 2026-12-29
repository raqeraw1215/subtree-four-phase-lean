# Four Extremal Phases for Subtree Counts in Nearly Complete Graphs

[Manuscript (PDF)](paper/main.pdf) · [Main Lean theorem](Subtree/Main.lean#L106) · [Axiom reports](checks/axioms.txt) · [Clean build](checks/clean-build.txt) · [Prior art](PRIOR_ART.md)

For a finite simple graph $G$, let $s_k(G)$ count all tree subgraphs on exactly $k$ vertices. Different edge sets on the same vertices count separately. The host may have other edges on those vertices.

## Four missing edges

Fix $n\ge17$ and $3\le k\le n$. Put $D=3(n+1)-4k$. Among graphs obtained by deleting four edges from $K_n$, the graph maximizing $s_k$ is **unique up to isomorphism**.

| Offset | Four edges to delete | Lean shape |
|---|---|---|
| $D\ge4$ | Star $K_{1,4}$ | `star` |
| $0\le D\le3$ | Triangle with a pendant edge | `paw` |
| $D=-1$ | Triangle plus a disjoint edge | `triE` |
| $D\le-2$ | Four disjoint edges | `match4` |

At $n=20$, tree orders $14,15,16,17$ give these winners in sequence. For $8\le n<17$ there are precisely six changes. At $n=8,12,16$, the star wins at $D=3$ and the matching wins at $D=-1$. All six corrected maxima are strict. The [small-order theorem](Subtree.lean#L11) covers every $n\ge8$. The paper also lists all feasible cases at $4\le n<8$.

The [graph theorem](Subtree/Main.lean#L106) quantifies over arbitrary finite vertex types. [UniquePhase](Subtree/Main.lean#L39) asserts existence, characterizes every maximizer, and includes an equality criterion and strict inequality for every nonisomorphic competitor. [strict_optimality](Subtree/Main.lean#L112) takes two sets of missing edges directly.

## Proof map

| Mathematical step | Lean source |
|---|---|
| Edge sets, reachability, the forest rank criterion | [Components](Subtree/Components.lean), [Rank](Subtree/Rank.lean) |
| Equivalence with Mathlib's tree predicate on the selected vertices | [Trees](Subtree/Trees.lean#L45) |
| Mark an oriented edge and count extensions | [DoubleCount](Subtree/DoubleCount.lean), [Extension](Subtree/Extension.lean#L58) |
| Choose the support and apply inclusion–exclusion | [Inclusion](Subtree/Inclusion.lean#L98), [Counts](Subtree/Counts.lean#L94) |
| Reduce to eight labels, check all edge insertions, distinguish orbits | [Labels](Subtree/Labels.lean), [Patterns](Subtree/Patterns.lean), [Catalogue](Subtree/Catalogue.lean), [Classification](Subtree/Classification.lean#L43) |
| Compute the signed forest weights and clear a positive denominator | [Profile](Subtree/Profile.lean), [Table](Subtree/Table.lean), [Scale](Subtree/Scale.lean) |
| Check 28 polynomial gaps and cover the integer regions | [Chambers](Subtree/Chambers.lean), [Comparison](Subtree/Comparison.lean#L148), [Small](Subtree/Small.lean) |

For $k\ge8$ seven templates are strictly bounded by averages of the candidates. Each average preserves the number of incident pairs. This leaves three successive comparisons. For smaller $k$ one substitution treats all competitors. The proof computes polynomial coefficients inside Lean. No output from a numerical sweep or external algebra system is trusted by the graph theorem.

## Any fixed number of missing edges

Let $H$ have $m$ edges and let $M$ be a matching of the same size. Write $W$ for the number of adjacent edge pairs, $C$ for the number of tree triples, and $T$ for the number of triangles. Normalize by the clique count, $f_H=s_k(K_n-E(H))/(\binom nk k^{k-2})$. Along every sequence with $n$ tending to infinity and $D$ fixed,

$$
n^3(f_H-f_M)\longrightarrow \frac38(2DW+C+9T).
$$

Lean proves the [limit for graph embeddings](Subtree/Asymptotic.lean#L118), the [second coefficient](Subtree/SecondOrder.lean#L99), and the [critical comparison](Subtree/Tie.lean#L97). The common denominator leaves the optimization of absolute counts unchanged. Normalizing by the sum of the counts over *all* tree orders leads to a different problem, studied by [Nistal](https://github.com/n1stal/conjecture-lab/blob/a7e5ffd2f9872763c0412b444229cb827eedc831/papers/near-complete/paper.tex).

**Further computer-assisted theorem.** For every fixed $m\ge29$ and all sufficiently large $n$ depending only on $m$, the unique winner is the star for $6D+m-2>0$ and the matching for $6D+m-2<0$. At equality write $m=6h+2$. The matching wins through $h=16$ and the star from $h=17$. The paper gives the full eventual table for smaller $m$ as well. The degree-sequence bound, exhaustive finite search and passage from 32 deletions to arbitrary larger sizes are proved in the manuscript with reproducible programs. These steps are outside the Lean formalization.

## Build and audit

Lean 4.24.0 is selected by [lean-toolchain](lean-toolchain). [lakefile.toml](lakefile.toml) pins Mathlib to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. [lake-manifest.json](lake-manifest.json) records every transitive revision. With Git and Elan installed, run from the repository root.

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean
```

For a clean rebuild of this package, with dependencies kept, use `python checks/verify.py` after fetching the cache. The script checks dependency commits, removes this package's build products using Lake, rebuilds and validates all 34 requested axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` occur. The `--record` flag refreshes the two tracked verification logs. Standard kernel decisions handle the finite certificates.

## Exact computations

The Python programs require only the standard library, Python 3.10 or later. Run with assertions enabled. Use `python checks/reproduce.py` to check the saved transcripts and regenerate both witness files in a temporary directory. Pass `--cc cc` to include the independent C check. The individual commands are below.

```sh
python experiments/exact.py
python experiments/positivity.py
python experiments/degree_bounds.py
python experiments/laplacian.py
```

- [Enumeration](checks/enumeration.txt) checks all 20,475 labelled four-edge sets in $K_8$, 498,486 pairs through $n=1000$, and 1,263 Matrix–Tree evaluations through $n=17$.
- [Positivity](checks/positivity.txt) reports the 28 certificates and an alternative 210 direct comparisons. Pass `--full` for the coefficients.
- [Degree bounds](checks/degree-bounds.txt) tests the fixed-$m$ leading scores by enumerating degree sequences. The [independent C99 audit](experiments/degree_audit.c) uses Havel–Hakimi and sharper capacity bounds. Compile with `cc -std=c99 -O2 experiments/degree_audit.c -o degree_audit` and run `./degree_audit`. Its [output](checks/degree-audit.txt) lists candidates before tie-breaking, ordered by $D=-6,\ldots,6$.
- [Laplacian check](checks/laplacian.txt) independently computes the third and fourth coefficients at the six leading ties and checks 40 points on the critical line.

To regenerate the two Lean witness files, run `python experiments/catalogue.py` and `python experiments/table.py`. These overwrite only [Catalogue.lean](Subtree/Catalogue.lean) and [Table.lean](Subtree/Table.lean). A normal build uses the checked-in witnesses. To compile the manuscript run `tectonic paper/main.tex` or use `latexmk -pdf main.tex` in `paper/`.

## Provenance

The requester supplied the question, proposed four phases, initial evidence, candidate methods and the conjectured leading limit. OpenAI Codex developed the proofs, code and further results and wrote the manuscript. The [review](PRIOR_ART.md) records overlap and search limitations. This project has not undergone independent human peer review.
