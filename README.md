# Exact Zero-Error Capacity and Strict Client Separation for Nonlinear Homomorphic Secret Sharing of Bitwise AND

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669) · Version 1.1.1 · 2027-01-01

[Zenodo concept DOI](https://doi.org/10.5281/zenodo.25873066) · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript source](main.tex) · [Finite verifier](verify.py) · [Citation](CITATION.cff)

## What the paper proves

Two clients independently share binary vectors with $s$ noncommunicating servers. Each server receives shares from **both** clients. Any $t$ servers together learn nothing about either input. A decoder receives one fixed-length binary reply per server and must recover the bitwise AND on every execution. The rate counts ANDs per downloaded bit.

**Theorem 1** bounds all two-client schemes with independent private tapes, including arbitrary nonlinear encoders, server functions and decoders. The decoder may learn more than the AND. For $1\le t<s$ and $g=\lceil(s-t)/t\rceil$,

$$
C_{\text{2-client}}(s,t)\le
\frac{1-t/s}{\log_2(1+2^{1/g})}
<1-\frac ts=C_{\text{1-client}}(s,t).
$$

**Theorem 2** gives a construction with limiting rate $(1-t/s)/\log_2 3$ at every threshold using independent encoders for individual bits. For $1\le t<s\le2t$ this is the **exact two-client capacity**, even with a transcript simulable from the output. In that range, two independently sharing clients cannot compute even one AND with binary affine reconstruction. At $s=2t+1$ the signed rate is a factor $(t+1)/\log_2 3$ above the optimum for binary linear reconstruction. For $d$-input AND a prime $p\ge d+1$ gives rate $(1-t/s)/\log_2 p$.

## Where the bound comes from

With the first vector fixed at all ones, the decoder must distinguish every second vector. Changing the first vector can make the output constant on a large subset, even as the replies vary. The converse compares the marginal law of each private group's whole reply map on this subset. The proof adapts reverse sampling from [Boyle, Gilboa, Ishai, Lin and Tessaro, Section 4.1, Proposition 9 and its extensions](https://doi.org/10.4230/LIPIcs.ITCS.2018.21).

If $s\le 2t$ **and** the decoder's transcript is simulable from the AND, grouping the servers and applying the established three-party lower bound already gives the high-privacy ceiling. The three-party result goes back to [Deepesh Data, Manoj M. Prabhakaran and Vinod M. Prabhakaran at CRYPTO 2014](https://doi.org/10.1007/978-3-662-44381-1_12). [Deepesh Data, Vinod M. Prabhakaran and Manoj M. Prabhakaran, IEEE Transactions on Information Theory 2016, Remark 1 and Theorem 11](https://arxiv.org/abs/1512.07735) give the per-link lower bound. Section 1.3 derives the restricted HSS implication and explains both hypotheses.

The signed construction combines [Fosli, Ishai, Kolobov and Wootters, Theorem 3](https://arxiv.org/abs/2111.10126) with the equality test that [Zhao and Sun, Section 4.2, Example 7 and Remark 4](https://arxiv.org/abs/2001.00539) attribute to [Feige, Kilian and Naor, Appendix B](https://doi.org/10.1145/195058.195408). One encoder supplies the sign for a gate. The servers use it on both contributions, so the clients need no shared randomness. A field extension supplies server points while each reply still costs a fixed number of bits. [Jia and Jafar, Corollary 2](https://arxiv.org/abs/1908.06957) study elementwise products with average download as the field size tends to infinity.

## Three servers, privacy against one

| Construction | Six-gate split | Finite rate | Limiting rate |
| --- | --- | --- | --- |
| Signed ternary, independent bits | $(5,5,5)$ | $6/15=0.400000$ | $2/(3\log_2 3)\approx0.420620$ |
| Fair coins, independent bits | $(5,6,6)$ | $6/17\approx0.352941$ | $2/(4+\log_2 3)\approx0.358104$ |
| Fair coins, paired vector coordinates | $(5,6,6)$ | $6/17\approx0.352941$ | $2/(4+\log_2 3)\approx0.358104$ |

The three-server capacity is bounded by

$$
\frac{2}{3\log_2 3}\le C_{\text{2-client}}(3,1)\le
\frac{2}{3\log_2(1+\sqrt 2)}.
$$

The endpoints round to 0.420620 and 0.524293. The exact capacity and the minimum cost for six gates remain open. The signed scheme uses uniform trits and independent fair signs. The fair-coin schemes use no ternary randomness and decode by XOR after unpacking. Their independent-bit construction extends to $2t+1$ servers at rate $2/(4t+\log_2 3)$.

For $\ell=2m+e$ with $e\in\{0,1\}$ write $w=\lceil m\log_2 3\rceil$. The two downloads are $3w+3e$ and $4m+w+3e$ bits, respectively. When an odd final bit $a$ follows packed trits $P$, the server sends $P+2^w a$. The decoder first removes that high bit.

One AND requires three bits and two ANDs require six with any decoder. For three ANDs, nine bits are optimal among decoders that multiply locally mapped replies in a group of order eight and then relabel the product. With unrestricted decoding the padded eight-bit splits $(3,3,2)$ and $(4,2,2)$ remain unresolved up to order. Passing the necessary tests gives no protocol.

## Reproduce the finite checks

From the directory containing `verify.py`, run

```sh
python3 -I -B -W error verify.py
```

Keep `verify.py` and `main.tex` together. Before any finite calculation, the program checks its own bytes with its digest field masked, then checks the adjacent manuscript. The checks cover the reviewed source byte for byte, including the statements, numbered equations, ordered labels and attribution passages. Even a change in spacing or line endings will stop the run. For a changed copy, restore the matching pair of files from the release.

The program uses only the Python standard library, reads no external dataset or lock file, makes no network requests and writes no files. A successful run exits with status 0 and ends with

```text
PASS: signed MDS sharing, 6/15, fair-coin 6/17, one-client layers and finite bounds
```

| Routines | Coverage |
| --- | --- |
| `check_scope_examples` | Exact one-gate trit laws, XOR reconstruction by a joint holder, and two distinct triples that decode to the same pair of bits. |
| `signed_mds` | Full blocks for $(2,1),(3,1),(3,2),(4,2),(5,2),(5,3)$ over fields of size 3 or 9. Every input, sign pattern, nonempty coalition of size at most $t$, and distinct reply tuple is covered. |
| `signed_block`, `signed_odd`, `signed_six` | Direct enumeration of $16\cdot324$ two-gate executions, 216 legal triples with a final high bit and all 19,683 legal packed triples on six gates. The 3,176,523 nonempty input/reply bins cover $324^3$ tapes per input. |
| `scalar_block`, `last_gate`, `odd_packing`, `ternary_pack`, `assignment_check` | Fair-coin scalar views and transcript laws, packed decoding and helper assignments through $t=5$. |
| `block_test`, `packed_test` | Vector construction at lengths 1, 2, 3 and 6, including the high-bit convention. |
| `finite_tests` | Exact entropy certificates, projection bounds, the $(2,2,1)$ support search, XOR alphabets and all five groups of order eight. |
| `layer`, `combine` and the auxiliary table searches | One-client blocks, restricted XOR and group tests in the appendices. |

For larger blocks the verifier counts equivalent executions with exact integer multiplicities. It checks each scalar view distribution and every translation of the polynomial mask space. Independent encoders give products of the view laws. Summing $2L$ independent masks in a space of size $B$ gives $B^{2L-1}$ tapes per aggregate mask. The program uses these weights to compare complete transcript laws and expands every distinct reply for decoding. The general capacity theorems have analytic proofs.

## Lean 4 formalization

The companion Zenodo archive `breaking-rate-one-third-zero-error-three-server-homomorphic-secret-sharing-and-lean4.tar.gz` (24,286,123 bytes; SHA-256 `583e588efcbcbeb43e6ecf0bde1aa59d6ae2da55265aaf614ab102e87d99ef67`) contains a Lean 4.35.0 library formalizing the twelve numbered results of `main.tex` (`HSS.upper`, `HSS.exactCapacity`, `HSS.family`, `HSS.maskMDS`, `HSS.dary`, `HSS.cuts`, `HSS.fairCoin`, `HSS.smallDownloads`, `HSS.table`, `HSS.shannonLP`, `HSS.projection`, and `HSS.xorMinimum`). The proofs were replayed independently with `leanchecker`, exported with `lean4export`, and checked by stock `nanoda_bin` using only `propext`, `Classical.choice`, and `Quot.sound`.

To verify the archive against the adjacent `main.tex` and `verify.py`:

```sh
mkdir -p lean4
tar -xzf breaking-rate-one-third-zero-error-three-server-homomorphic-secret-sharing-and-lean4.tar.gz -C lean4
cd lean4
shasum -a 256 -c SHA256SUMS
python3 -W error -IB audit.py
python3 -W error -IBO audit.py
```

To rebuild from source and replay both independent kernel checks on Linux (with the pinned Lean 4.35.0 toolchain, `lean4export`, `nanoda_bin`, and XZ Utils on `PATH`, supplying an unused output directory):

```sh
bash replay.sh ../hss-reproduction
```

## AI Disclosure

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

## Release and licenses

The [concept DOI 10.5281/zenodo.25873066](https://doi.org/10.5281/zenodo.25873066) identifies the series. The [first release](https://doi.org/10.5281/zenodo.25873067) appeared on 2027-01-01 as *Three-Server Homomorphic Secret Sharing of Bitwise AND above Rate 1/3 with Zero Error*, introducing the paired-vector construction and finite three-server bounds. [Version 1.1.0](https://doi.org/10.5281/zenodo.25878490) added the comparison with a joint holder, the matching high-privacy capacity, and independent single-bit constructions; version 1.1.1 adds the accompanying Lean 4 formalization archive.

The self-contained LaTeX source includes the proofs and bibliography. The manuscript (`main.tex`, `main.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [MIT License](LICENSE) covers `verify.py` and the companion Lean 4 library. See [CITATION.cff](CITATION.cff) for software and preprint citations.
