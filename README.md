# Three-Server Homomorphic Secret Sharing of Bitwise AND above Rate 1/3 with Zero Error

Qian Peng and Peiwei Wu · 2027-01-01  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

Three servers compute six coordinatewise ANDs with perfect single-server privacy and zero error. They send 5, 6, and 6 bits, for a download rate of $6/17>1/3$. The first server has a three-symbol reply on two coordinates. Packing three such replies uses five bits because $3^3=27$.

For $\ell=2m+r$ with $r\in\{0,1\}$, the total fixed download is $4m+\lceil m\log_2 3\rceil+3r$ bits. The rate tends to $2/(4+\log_2 3)\approx 0.3581$. The three replies together have a distribution determined solely by the AND output.

## Scope

The two clients share their vectors independently. Each client uses two coordinates of its own vector in one block. A single holder of both vectors can run these two encoders with independent coins. The construction does not establish the same rate for $2\ell$ independently shared single bits. The lower bounds assume separate vector encoders.

| ANDs | Achieved download | What the lower bounds establish |
| ---: | ---: | --- |
| 1 | 3 bits | Optimal for arbitrary decoding. |
| 2 | 6 bits | Five bits are impossible for arbitrary decoding, including nonlinear decoding. |
| 3 | 9 bits | Optimal for an ordered product of three locally mapped replies in any group of order eight, followed by any output map. |
| 6 | 17 bits | Achievability only. |

For three ANDs and an unrestricted decoder, the eight-bit splits $(3,3,2)$ and $(4,2,2)$ remain unresolved up to server order.

## Reproduce the results

Run the following commands in the directory containing `main.tex` and `verify.py`.

```sh
python3 -I -B verify.py
```

The verifier uses only the Python standard library and requires no external solver or data. A successful run exits with status zero and ends with `PASS: fixed-length zero-error rate 6/17 > 1/3`.

| Manuscript | Verifier routines | Check |
| --- | --- | --- |
| Sections 2 and 6 | `block_test`, `packed_test` | All input and coin pairs on one- and two-coordinate blocks, view and transcript histograms, and packed decoding at lengths 1, 2, 3, and 6. |
| Section 3 | `dual_certificate`, `shannon_lp`, `projection_test` | Exact entropy certificates and partitions at lengths 1 through 3. |
| Section 4 | `two_bit_search`, `dual_reject`, `orientation_reject` | All 20 starting cases for the split $(2,2,1)$, with 99,895 union states, 5,181 refinement states, and 67 final bit-assignment tests. |
| Section 5 | `xor_csp`, `check_group` | Minimum single-server alphabet sizes 2, 3, and 6 after local maps into XOR, and the eight-bit exclusion for all five groups of order eight. |

For six coordinates, the verifier checks all 27 first codes against all pairs of six-bit helper replies. It then checks 110,592 nonempty classes of executions, using exact multiplicities. Each of the 4,096 input pairs accounts for $2^{30}$ pairs of random tapes. The theorem for all lengths and the reductions to finite searches are proved in the manuscript.

## Build the paper

The LaTeX source includes its bibliography, proofs, and tables. With a populated Tectonic cache, the following command builds the paper offline in a separate directory.

```sh
mkdir -p build
tectonic --only-cached --outdir build main.tex
```

## Citation and licenses

`CITATION.cff` gives the software citation and the preferred preprint citation. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier is distributed under the [MIT License](LICENSE).
