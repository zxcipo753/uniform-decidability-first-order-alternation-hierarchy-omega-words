# Uniform Decidability of Covering, Separation, and Membership for All Positive Integer Levels of the First-Order Alternation Hierarchy on Infinite Words

Qian Peng and Peiwei Wu  
December 30, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

Given Büchi automata for $K,L_1,\ldots,L_s$ and a positive integer $k$, the algorithm decides whether finitely many $\Sigma_k[<]$ languages cover $K$ with each member disjoint from some $L_i$. It also handles the Boolean closure $\mathcal{B}\Sigma_k[<]$. On a positive instance it returns a list of sentences. A single forbidden language gives separation. Taking the complement of $K$ as that language gives membership.

## Reproduction

Run from the repository root with Tectonic and Python 3.8 or later. The Python checks use only the standard library. Check the distributed files before rebuilding the PDF.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
tectonic main.tex
```

The script compares bounded games with atomic-diagram tests, checks Büchi acceptance on ultimately periodic words, and exercises bounded covering, rotation, insertion, simultaneous exits and slot comparisons. The general decision procedure and the proof of termination are in the paper. The script does not implement the unbounded proof search.
