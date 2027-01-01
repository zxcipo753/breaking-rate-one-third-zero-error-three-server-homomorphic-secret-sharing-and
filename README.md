# Exact Zero-Error Capacity and Strict Client Separation for Nonlinear Homomorphic Secret Sharing of Bitwise AND

Qian Peng and Peiwei Wu · Version 1.1.0 · 2027-01-01

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript source](main.tex) · [Finite verifier](verify.py) · [Citation](CITATION.cff)

## What the paper proves

Two clients independently share binary vectors with $s$ noncommunicating servers. Each server receives shares from **both** clients. Any $t$ servers together learn nothing about either input. A decoder receives one fixed-length binary reply per server and must recover the bitwise AND on every execution. The rate counts ANDs per downloaded bit.

**Theorem 1** bounds all two-client schemes, including arbitrary nonlinear encoders, server functions and decoders. For $1\le t<s$ and $g=\lceil(s-t)/t\rceil$,

$$
C_{\text{2-client}}(s,t)\le
\frac{1-t/s}{\log_2(1+2^{1/g})}
<1-\frac ts=C_{\text{1-client}}(s,t).
$$

**Theorem 2** achieves $(1-t/s)/\log_2 3$ at every threshold using independent encoders for individual bits. For $1\le t<s\le2t$ this is the **exact two-client capacity**, even with a transcript simulable from the output. At $s=2t+1$ the rate is a factor $(t+1)/\log_2 3$ above the optimum for binary linear reconstruction. For $d$-input AND a prime $p\ge d+1$ gives rate $(1-t/s)/\log_2 p$.

The signed construction combines linear HSS from [Fosli, Ishai, Kolobov and Wootters, Theorem 3](https://arxiv.org/abs/2111.10126) with equality randomization from Feige, Kilian and Naor (1994, Appendix B) and [Zhao and Sun, Section 4.2, Example 7 and Remark 4](https://arxiv.org/abs/2001.00539). The value $1/(2\log_2 3)$ already arises for communication to Charlie in the three-party setting, with the lower bound of Data, Prabhakaran and Prabhakaran (CRYPTO 2014, IEEE Transactions on Information Theory 2016, Theorem 11). The HSS converse allows each reply to depend on shares from both input holders.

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

The endpoints round to 0.420620 and 0.524293. The exact value remains open. The signed scheme uses uniform trits and independent fair signs. The fair-coin schemes use no ternary randomness and decode by XOR after unpacking. Their independent-bit construction extends to $2t+1$ servers at rate $2/(4t+\log_2 3)$.

For $\ell=2m+e$ with $e\in\{0,1\}$ write $w=\lceil m\log_2 3\rceil$. The two downloads are $3w+3e$ and $4m+w+3e$ bits, respectively. When an odd final bit $a$ follows packed trits $P$, the server sends $P+2^w a$. The decoder first removes that high bit.

One AND requires three bits and two ANDs require six with any decoder. For three ANDs, nine bits are optimal among decoders that multiply locally mapped replies in a group of order eight and then relabel the product. With unrestricted decoding the eight-bit splits $(3,3,2)$ and $(4,2,2)$ remain unresolved up to order.

## Reproduce the finite checks

From the directory containing `verify.py`, run

```sh
python3 -I -B -W error verify.py
```

The program uses only the Python standard library. It reads no external data and requires no solver. A successful run exits with status 0 and ends with

```text
PASS: signed MDS sharing, 6/15, fair-coin 6/17, one-client layers and finite bounds
```

| Routines | Coverage |
| --- | --- |
| `signed_mds` | Full blocks for $(2,1),(3,1),(3,2),(4,2),(5,2),(5,3)$ over fields of size 3 or 9. Every input, sign pattern, nonempty coalition of size at most $t$, and distinct reply tuple is covered. |
| `signed_block`, `signed_odd`, `signed_six` | Direct enumeration of $16\cdot324$ two-gate executions, 216 legal triples with a final high bit and all 19,683 legal packed triples on six gates. The 3,176,523 nonempty input/reply bins cover $324^3$ tapes per input. |
| `scalar_block`, `last_gate`, `odd_packing`, `ternary_pack`, `assignment_check` | Fair-coin scalar views and transcript laws, packed decoding and helper assignments through $t=5$. |
| `block_test`, `packed_test` | Vector construction at lengths 1, 2, 3 and 6, including the high-bit convention. |
| `finite_tests` | Exact entropy certificates, projection bounds, the $(2,2,1)$ support search, XOR alphabets and all five groups of order eight. |
| `layer`, `combine` and the auxiliary table searches | One-client blocks, restricted XOR and group tests in the appendices. |

For larger blocks the verifier counts equivalent executions with exact integer multiplicities. It checks each scalar view distribution and every translation of the polynomial mask space. Independent encoders give products of the view laws. Summing $2L$ independent masks in a space of size $B$ gives $B^{2L-1}$ tapes per aggregate mask. The program uses these weights to compare complete transcript laws and expands every distinct reply for decoding. The general capacity theorems have analytic proofs.

## Release and licenses

Version 1.1.0 continues the [Zenodo preprint series](https://doi.org/10.5281/zenodo.25873066). The [first release](https://doi.org/10.5281/zenodo.25873067) appeared on 2027-01-01 as *Three-Server Homomorphic Secret Sharing of Bitwise AND above Rate 1/3 with Zero Error*. It introduced the paired vector construction and finite three-server bounds.

The self-contained LaTeX source includes the proofs and bibliography. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier is distributed under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for software and preprint citations.
