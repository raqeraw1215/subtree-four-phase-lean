# Literature and priority review

Search date 29 December 2026 (UTC). This is a bounded search, not a certification of priority.

## Question and assessment

Which graph on $n$ vertices with $\binom n2-m$ edges has the largest coefficient of order $k$ in its subtree polynomial? Equivalently, which deletion pattern $H$ minimizes the chance that a uniform labelled $k$-tree of the clique meets $E(H)$? Summing the spanning-tree counts of all induced $k$-vertex host graphs gives a third formulation. The comparison keeps **both** $m$ and $k$ fixed.

I found a close predecessor for the formulas and the location of the transition. I did not find a preceding statement or proof of the four exact intervals, the two intermediate winners, the cutoff with its six exceptions, or the eventual diagram for every fixed $m$. The manuscript presents those findings as the contribution. It makes no priority claim for forest inclusion, the use of inclusion–exclusion, the adjacent-pair effect, the spanning maximum, the elementary counting technique or the list of small graphs.

Three quantities should be distinguished. Write $s_k$ for an absolute count. Dividing it by $\binom nk k^{k-2}$ gives $f_H$, with the **same denominator** for all competitors. Dividing by $\sum_j s_j(G_H)$ gives a probability $p_{G_H}(k)$ whose denominator changes with $H$. If $r(k)=s_k(G_U)/s_k(G_L)$, the probability ratio is $r(k)/\mathbb E_L r(K)$, wherever these ratios are defined. A comparison with that expectation does not determine a comparison with 1.

## The four requested texts

### Jaime Nistal, 28 December 2026

[The order of a uniform tree subgraph near the complete graph, pinned source](https://github.com/n1stal/conjecture-lab/blob/a7e5ffd2f9872763c0412b444229cb827eedc831/papers/near-complete/paper.tex). The paper file on the default branch had the same Git blob as the requested commit at review time, `c714d59e25894fbd8e392bdd7834fa8957c3f530`.

* “Forest inclusions” already defines the clique avoidance fraction, the absolute-count conversion, zero contribution for cyclic subsets, and the full fixed-order sieve. For a forest with $r$ edges, $v$ endpoints in its support and component product $c$, the probability is $c(k)_v/((n)_v k^r)$. The uniform estimate $g_B\le(2/n)^r$ also appears there.
* “Comparisons before normalization” already gives the exact *disjoint minus adjacent* pair term
  $$\frac{(k-1)(k-2)(4k-3n-3)}{k(n)_4}.$$
  The sign convention here is reversed. That section bounds the aggregate remainder by $O(b(m+1)/n^3)$, with $b$ the number of differing pairs in the respective comparison. It treats the equal-pair triangle versus three-star difference $4(k)_4/(k^3(n)_4)$ exactly. Its estimates already separate the raw star and matching away from the transition in the fixed-$m$ regime.
* “The normalization is decisive” evaluates the effect of the graph-dependent denominator. Theorem 1 concerns $p_G$, for sufficiently large $n$ and $2\le m\le\varepsilon n$. For each nonspanning order the star deletion gives the largest such mass and the matching the smallest. At spanning order the inequalities reverse. The same work treats the mean.
* For bounded $D=3(n+1)-4k$, a pair difference is of order $n^{-3}$ or zero, on the scale of the remainder. Resolving the triples and some fourth-order terms matters. For example at $(n,k)=(20,16)$ the raw maximum occurs at a triangle plus an independent edge, a nonspanning order. This illustrates the distinction in objectives, not a test of the unspecified lower threshold in Nistal's theorem.

### Scott Schubr, 29 November 2026

[Order Comparisons for Random Subtrees on Graphs with Pendant Cycles and Nearly Complete Graphs, edition 1](https://research.luminaryoddities.org/LO-2026-0245/v/1), [deposit](https://doi.org/10.5281/zenodo.24663405). Equation (2) gives the weighted count for a clique on $m$ vertices with a special additional vertex. In its notation the coefficient of the elementary symmetric sum $e_j$ in $s_{\ell+1}$ is $\binom{m-j}{\ell-j}j\ell^{\ell-j-1}$ for $1\le j\le\ell$. The clique-only term is $\binom m{\ell+1}(\ell+1)^{\ell-1}$. This includes a star-supported complement. Theorem 2.1 compares changes of weights.

The proof of Theorem 3.1 gives conditional forest extension, the uniform choice of a $k$-set and the exact one-edge and two-edge inclusion probabilities. The latter pair are $3(k)_3/(k^2(n)_3)$ and $4(k)_4/(k^2(n)_4)$. The theorem and Corollary 3.2 compare successive graphs under **addition** of one edge. The paper even discusses a four-missing-edge example in the closing discussion, about whether every insertion is allowed by its bound. It does not rank the shapes at fixed size.

I followed its references to [Schubr, LO-2026-0162, edition 2](https://research.luminaryoddities.org/LO-2026-0162/v/2), [deposit](https://doi.org/10.5281/zenodo.24564864). Lemma 2.1 and Proposition 2.2, equations (2)–(5), explicitly give the general forest extension and inclusion formula and the single and pair specializations. Conditioning on order removes the activity parameter. Its activity transition concerns correlations, not a change in the optimal deletion graph. I also checked [the consolidated fifth edition of the Cameron–Mol manuscript](https://doi.org/10.5281/zenodo.25640723), dated 25 December. Its near-complete results concern adding edges and comparing order distributions.

### Jungang Chen, Xian'an Jin, Zhuo Li and Hongxia Ma

[Subtree Counts and the Maximum Mean Subtree Order, arXiv:2609.14355v1](https://arxiv.org/abs/2609.14355v1). Proposition 4.1 couples uniform labelled clique subtrees of consecutive orders by inclusion. Theorem 5.1 gives $s_{k+1}(G)/s_{k+1}(K_n)\le s_k(G)/s_k(K_n)$ for a fixed host, and Corollary 6.2 gives the mean maximizer. The event interpretation of $f_H$ is already present. The ordering varies $k$ with one host fixed.

### Stijn Cambie, Jorik Jooken and Stephan Wagner

[On the extrema of the mean subtree order of graphs, arXiv:2508.20593v2](https://arxiv.org/abs/2508.20593v2). The September 2026 revision matters. Section 3, Proposition 3.1 and Lemmas 3.2–3.3, compares spanning with almost-spanning trees and then arbitrary orders using sums over induced subgraphs. The proof of Lemma 3.2 explicitly gives the clique count. Corollary 3.4 compares the spanning probability to the clique's. The discussion before it distinguishes prescribed order from prescribed order and size. The maximum of the mean is also addressed. These results do not order the different $H$ at one prescribed $k$.

## Earlier and neighboring results

| Work | Overlap and limit of the inference |
|---|---|
| [J. W. Moon, *Counting Labelled Trees*, Canadian Mathematical Monographs 1 (1970)](https://www.math.ucla.edu/~pak/hidden/papers/Moon-counting_labelled_trees.pdf#page=31) | Sections 6.2–6.3, Theorems 6.1–6.2, give the extension count and the complement-forest sieve for spanning trees. Theorems 5.3–5.4 give the matching and star special cases. Applying the spanning sieve on each $k$-set gives the fixed-order version by summation. |
| [P. J. Cameron and M. Kagan, arXiv:2210.09009](https://arxiv.org/abs/2210.09009) | Theorem 1 gives the fixed-forest formula, via contraction and a Laplacian minor. The arXiv record and the PDF use slightly different titles. |
| [D. R. Shier, J. Res. Nat. Bur. Standards 78B (1974), 193–196](https://nvlpubs.nist.gov/nistpubs/jres/78B/jresv78Bn4p193_A1b.pdf) | Matching deletion maximizes the number of spanning trees for $2m\le n$. This includes the endpoint $k=n$ of our theorem. |
| [B. Gilbert and W. Myrvold, Networks 30 (1997), 97–104](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291097-0037%28199709%2930%3A2%3C97%3A%3AAID-NET4%3E3.0.CO%3B2-F) | Compares spanning counts with complements made up of paths and cycles. |
| [S. Tamura and J. L. Palacios, arXiv:2609.33979](https://arxiv.org/abs/2609.33979) | Uses the same adjacent-edge statistic, called the interaction number, for stability and higher rankings by spanning count. The nine-place result assumes at least six deletions. The host order is the tree order. |
| [A. J. Chin, G. Gordon, K. J. MacPhee and C. Vincent, J. Graph Theory 89 (2018), 413–438](https://doi.org/10.1002/jgt.22359) | The broad optimal-graphs questions about normalized statistics supply context. We do not solve their unrestricted fixed-size problem. |
| [Z. Luo, K. Xu and J. Tian, Discrete Math. 347 (2024), 113654](https://doi.org/10.1016/j.disc.2023.113654) | Complete-graph order probabilities, marked subtrees and edge dependence. |
| [R. Ahlswede and G. O. H. Katona (1978)](https://doi.org/10.1007/BF01902206) | Classical fixed-size adjacent-pair optimization. The fixed-offset objective also contains three-edge trees and triangles, and the next coefficient can break a tie. |

## Search record and limits

The review included the September revisions and material from the last week of December. The following are representative queries, including negative searches. The linked primary records above and the named repository snapshots below are the basis for the assessment.

* **arXiv and journals.** Searched title, abstract and full-text indexes with “subtree counts”, “subtree order”, “k-vertex tree subgraphs”, “fixed number of edges”, “subtree polynomial”, “number of spanning trees”, “almost complete graphs”, “matching deletion”, “four deleted edges”, “prescribed order”, “quasi-complete”, “three-edge paths”, “adjacent pairs” and variants. Also queried the arXiv API for `all:"subtree order" OR all:"subtree counts"` in decreasing submission order. Consulted journal records, Crossref, OpenAlex, the NIST scan and arXiv full texts. Results about a tree as host, connected induced subgraphs, local mean order, or a global sum over all orders do not supply the required comparison.
* **GitHub code.** Searched such combinations as “tree subgraph” with “near-complete”, “missing-edge patterns” with “subtree”, “subtree” with “four deleted edges”, and “extremal phases” with “subtree”. The [Conjecture Lab manuscript](https://github.com/n1stal/conjecture-lab/tree/a7e5ffd2f9872763c0412b444229cb827eedc831/papers/near-complete) was the close hit. [Distance-two insertions](https://github.com/Addes4/conjecture-lab/blob/57c1b4c5cff5bda98dabd516811e1a773bf23f35/preprints/Distance-two-insertions-for-random-subtrees-December-17-2026/build/paper.tex) concerns a change to the graph by one edge.
* **Commits and issues.** Queried the separate indexes for “subtree counts” and “complete graph”, “near-complete” and “subtrees”, “subtree order” and “matching”, “tree subgraphs” and “near-complete”, and “subtree” with “deleted edges” and “extremal”. The [Nontheorems experiment](https://github.com/nahatav/nontheorems/commit/8ecb62ea26fa4d08494e80c0bbfc8b64125103ba) checks improvement of the mean under an edge insertion through order 16. No matching fixed-coefficient result appeared in the issue hits reviewed.
* **Zenodo.** Direct record queries included “subtree order” AND “complete graph”, “subtree counts” AND “tree subgraph”, “nearly complete graphs” AND “subtree”, “tree subgraphs” AND “matching”, and “subtree counts” AND “extremal”. The relevant results were Schubr's. The three DOIs above were checked through the Zenodo and DataCite records.
* **Public AI-assisted research.** Searched Conjecture Lab, [TrureTuring](https://github.com/the-omega-institute/trureturing/blob/3a5b640893dbffc0e4d843ba25c868fb60a22e61/Problems/cambie-jooken-wagner-mean-order-comparison.md), [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures), [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) and [Sniper](https://github.com/FlareZ123/sniper) by repository and/or indexed pages. The TrureTuring material surfaced by “mean subtree order” concerned comparison with connected sets. I found no earlier formalization of this phase theorem.
* **Limitations.** GitHub's ranked search and default-branch coverage are incomplete. Several initial GitHub requests were rate-limited and succeeded on retry. Direct Google Scholar requests gave a verification screen and the Semantic Scholar API returned a rate limit. Their coverage is not assumed. Some related works were screened by abstract or metadata only. No search can exclude unindexed manuscripts, private work, simultaneous discovery or alternate terminology. No independent human referee or external model reviewer is claimed.
