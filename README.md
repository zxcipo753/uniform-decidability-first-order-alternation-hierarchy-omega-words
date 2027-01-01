# Uniform Decidability of the First-Order Quantifier Alternation Hierarchy on Infinite Words

Qian Peng and Peiwei Wu  
December 30, 2026 · v1.0.3 · [Concept DOI](https://doi.org/10.5281/zenodo.25777863)

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

The [earlier preprint](https://doi.org/10.5281/zenodo.25778613) contains the original covering theorem. The present manuscript also treats uniform tests for comparison trees, the optimal Boolean test count, successor with or without a first-position predicate, and trees with selected mixtures of levels.

## Results

Given Büchi automata for $K,L_1,\ldots,L_s$ and a positive integer $k$, Theorem A decides whether finitely many $\Sigma_k[<]$ languages cover $K$ with each member disjoint from some $L_i$. It also handles the Boolean closure $\mathcal{B}\Sigma_k[<]$. On a positive instance it returns a list of sentences. One forbidden language gives separation. Using the complement of $K$ as the sole forbidden language gives membership.

Theorem B computes tests before seeing any tree. They preserve existence of a solution with the prescribed automaton labels on every finite rooted tree of comparisons and agreements at **one** level $k$ in the compact space of infinite words. For paths this gives an automaton recognizing comparison chains of all positive lengths when the label fibers are given by Büchi automata. The least sufficient total quantifier bound per prenex test and the least number of positive inputs to a Boolean separator are separate quantities. The latter can be unbounded even at level one over two letters. No elementary running-time estimate is claimed.

Section 6.4 extends Theorems A and B and the optimal test count to order with successor, with or without a first-position predicate. At level one the two signatures differ. A forward window avoids revealing the beginning of the word. Section 6.5 also permits comparisons and agreements at levels $1$ and $k$ in one tree in each of the three signatures, and computes the least common quantifier bound. Section 6.6 allows all three levels $1,2,3$ together, again in each fixed signature. Section 12 gives the proofs of these extensions. Theorem C treats regular families of finite-sort trees with nondecreasing indices, including a cut that is erased at low indices and respected at higher ones.

## Lean 4.35.0 companion

The companion archive contains the Lean sources and verification records from two runs. The formalization proves the compact obstruction (Proposition 2.3), the path criterion (Lemma 2.4), and the compact representative lemma (Lemma 10.1). It verifies Büchi complementation, formula compilation and affirmative searches at every level in both fragments. Its proof of the positive level-one case of Theorem A uses a separate algorithm based on bounded forbidden scattered subwords.

For Theorem B, the proof establishes existence of one finite family for all same-level trees and verifies minimization given a sufficient bound. For Theorem C, a fixed failed demand has a finite witness on a compact Hausdorff space with closed label fibers and clopen tests. The formalization leaves open how to compute the initial bound in general. The chain automaton, the full decision procedures of Theorems A, B and C and the extensions of Section 6 remain outside its scope. See the companion’s `SCOPE.md` for the hypotheses of the abstract lemmas.

Extract the archive into an empty directory beside the manuscript directory `upstream`. From the directory containing `roots.txt` run

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB -W error verify_evidence.py
python3 -IB -W error check_scope.py ../upstream/main.tex
```

The first script checks the retained evidence with Python and XZ. The second checks the manuscript fingerprint and statement locations recorded for the archived sources. Run it with the matching archived manuscript. A revised source with unchanged theorem statements still needs an updated fingerprint and line index. Neither check reruns a Lean kernel.

## Checking and building

The source distribution requires Python 3.8 or later for the finite checks. The script uses only the standard library. To verify this distribution and run the checks from its root, use

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -IB -W error verify.py
```

The same checks run with Python optimization enabled. The script compares bounded games with atomic diagrams, checks Büchi transition effects on ultimately periodic words and exercises rotation, insertion, simultaneous exits, slot comparisons and shared branching. It also checks the Boolean minimum against exhaustive upset choices on small orders and compares acceptance before and after the successor coding on sample automata. The general proof-list search, exact test families and termination are proved in the paper. The program does not implement the unrestricted decision procedure.

The manuscript is self-contained in `main.tex`, including the bibliography. To build a PDF with Tectonic, use `SOURCE_DATE_EPOCH=0 tectonic --only-cached -Z deterministic-mode main.tex`.
