# Uniform Decidability of Covering, Separation, and Membership for All Positive Integer Levels of the First-Order Alternation Hierarchy on Infinite Words

Qian Peng and Peiwei Wu  
December 30, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

The [published preprint](https://doi.org/10.5281/zenodo.25778613) contains the original covering result. This expanded source includes the uniform tree theorem, the optimal Boolean test count and the extension to successor with or without a first-position predicate. The published PDF predates these additions.

## Results

Given Büchi automata for $K,L_1,\ldots,L_s$ and a positive integer $k$, Theorem A decides whether finitely many $\Sigma_k[<]$ languages cover $K$ with each member disjoint from some $L_i$. It also handles the Boolean closure $\mathcal{B}\Sigma_k[<]$. On a positive instance it returns a list of sentences. One forbidden language gives separation. Taking the complement of $K$ gives membership.

Theorem B computes tests before seeing any tree. They preserve existence of a solution with the prescribed automaton labels on every finite rooted tree of comparisons and agreements at **one** level $k$ in the compact space of infinite words. The least sufficient total quantifier bound for the test family and the least number of positive inputs to a Boolean separator are separate quantities. The latter can be unbounded even at level one over two letters. No elementary running-time estimate is claimed.

Section 6.4 extends Theorems A and B and the optimal test count to order with successor, with or without a first-position predicate. At level one the two signatures differ. A forward window avoids revealing the beginning of the word. Section 6.5 also permits comparisons and agreements at levels $1$ and $k$ in one tree in each of the three signatures, and computes the least common quantifier bound. Section 6.6 allows all three levels $1,2,3$ together, again in each fixed signature. Theorem C treats regular families of finite-sort trees with nondecreasing indices, including a cut that is erased at low indices and respected at higher ones.

## Checking and building

The source distribution requires Python 3.8 or later for the finite checks. The script uses only the standard library. To verify this distribution and run the checks from its root, use

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

The script compares bounded games with atomic diagrams, checks Büchi transition effects on ultimately periodic words and exercises rotation, insertion, simultaneous exits, slot comparisons and shared branching. It also checks the Boolean minimum against exhaustive upset choices on small orders and compares acceptance before and after the successor coding on sample automata. The general proof-list search, exact test families and termination are proved in the paper. The program does not implement the unrestricted decision procedure.

The manuscript is self-contained in `main.tex`, including the bibliography. To build a PDF with Tectonic, use `tectonic main.tex`.
