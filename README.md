# The Fang–Huang conjecture and the average Hamming distance of sets of density 1/16

Maxwell Koegler · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24811372.svg)](https://doi.org/10.5281/zenodo.24811372) · [PDF](Koegler_Fang-Huang_Hamming_density_1-16.pdf) · source: `main.tex`

In 1977, Ahlswede and Katona asked how close together, on average, the points of a set in the Hamming cube can be. Subcubes were known to be optimal when the set makes up 1/2, 1/4, or 1/8 of the cube, and known to fail at 1/32. This paper proves a conjecture of Fang and Huang that settles 1/16: subcubes win there too. It also proves a stability version, sharp up to constants: a set that comes within δ of the minimum differs from some subcube in at most O(δ)·|F| points, independently of the dimension, and the same holds at density 1/8.

## Checking the work

The middle regime of the proof is computer-assisted: 1,295 explicit inequalities, each checked by two independently written programs in rigorous interval arithmetic. Everything they check is stated precisely in the paper, so a reader can check the programs against the text. The scripts need Python 3 and `mpmath` 1.3.

| Script | Checks | Arithmetic |
|---|---|---|
| `verify_S.py`, `check_S_indep.py` | Gaussian regime (Prop. 5.1) | exact rationals / mpmath intervals |
| `verify_L.py` | near-extremal constant Q(1/6) (Prop. 6.2) | exact rationals |
| `verify_M.py`, `check_M_indep.py` | majorant positivity and the 1,295 middle-regime inequalities (Props. 7.1, 7.8) | exact rationals / mpmath intervals |
| `margin_M.py` | the same inequalities at threshold 373/250, for the stability theorem (Prop. 9.1) | both back-ends |
| `stab_consts.py` | constants of the density-1/8 stability theorem | exact rationals |

Run from this folder, for example `python3 src/verify_M.py B 0 4` (chunk 0 of 4). The `.out` files are the outputs of our runs; Appendix A of the paper lists every command. The largest check takes about 40 single-core minutes, split into chunks.

An AI system was used in developing and checking the proof (see the paper's acknowledgements). It hasn't yet been read by an independent human expert, so corrections, questions, and simplifications are very welcome: open an issue or email max.koeg@gmail.com.

## Citing and license

Please cite the Zenodo record: Maxwell Koegler, *The Fang–Huang conjecture and the average Hamming distance of sets of density 1/16*, preprint (2026), [doi:10.5281/zenodo.24811372](https://doi.org/10.5281/zenodo.24811372). The paper is licensed under CC BY 4.0 and the code under the MIT License; see `LICENSE`.
