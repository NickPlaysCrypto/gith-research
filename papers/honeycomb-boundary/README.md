# Boundary ranks and strict variational bounds for honeycomb matchings

nickplayscrypto · Version 1 · 12 December 2026

The article is a preprint. Its source is `honeycomb.tex`. Compile with `tectonic honeycomb.tex` or run XeLaTeX until cross-references stabilize. All computations use unit monomer and dimer activities. The supplied programs make no network requests. The reference enclosure is used for comparison only.

## Reproduction

In the extracted directory run

```sh
cd supplement
sh replay.sh
sh replay.sh full
```

The short run verifies all saved checksums, recomputes paired and one-row certificates through 14 cells, tests all saved trial matrices and smaller direct enumerations, and runs the fixed-length span tests. The full run also recomputes both main recurrence calculations through 19 cells and regenerates all twelve numerical states. Both runs work in a fresh temporary folder whose location is printed. The full run takes several minutes. Use a C++17 compiler named `c++`, a 64-bit Python with NumPy and mpmath, and a POSIX shell with `shasum` or `sha256sum`. Leave assertions enabled. The tested versions were Python 3.14.3, NumPy 2.4.3 and mpmath 1.3.0. Numerical byte comparisons in the full run may depend on library versions. The rational certificate checks on the supplied inputs do not require recreating the numerical optimization.

## Recurrence calculations

The source `krylov.cpp` has two modes. They share the subset transfer and use different moment sequences, certificate tests and primes. To reproduce the main paired certificate on its own, run the following in `supplement`.

```sh
c++ -O3 -std=c++17 -DPAIRED_CHECK krylov.cpp -o paired
./paired 2 19 1000033 > reproduced.txt
cmp paired.txt reproduced.txt
```

Each line of `paired.txt` gives the number N of two-site cells, prime, rank R, first and last coefficients of the numerator padded to length R, last denominator coefficient, and the nonzero constant returned by the polynomial gcd. Each run verifies degree, normalized constant, coprimality and every required congruence directly before reporting. The output is a summary. Recompute it to check the proof.

Without `-DPAIRED_CHECK` the columns are N, prime, bracelet count, nullity, predicted rank, one-row complexity, degree of the gcd with the sign-reflected polynomial, last connection coefficient and three initial shifted one-row moments. See `modes.txt` for the main prime, `second.txt` for a second prime and `control.txt` for a deliberate rank drop at prime 113. The direct cycle enumerator in `verify.py` uses no subset transform.

## Exact and numerical checks

- `span.py` and `span.txt` compute equal-length word ranks modulo 1009 through height five.
- `flow.py` produces the saved `rgD.json` files, where D is the bond cap. Each file holds the history and two final matrices. The values `h` and `two` refer to the one-row and squared-norm rates. The list `s` holds the normalized singular values before the recorded compression.
- `bounds.py` checks positive definite inequalities and rational log enclosures on rounded matrices. The `lower` and `upper` fields of `bounds.json` bound the trial rate, not both sides of the unknown pressure. The reported gap uses the reference upper endpoint. The ratio intervals use the recorded, finite decimal singular values.
- `verify.py` checks small cases, rank identities, singular matrix cases and the reported compression diagnostics. See `verify.txt` for the results.
- `reference.json` contains the two numerical endpoints from [submission 251469](https://github.com/lefttosolve2/open-math-agents/pull/251469), revision `f33cf8ffb441`. It builds on the matrix witness from [submission 222235](https://github.com/lefttosolve2/open-math-agents/pull/222235). Neither the earlier witness nor its code is distributed here.

All-width equality of the scalar order with the rank remains conjectural. The compression error relations are numerical observations. The paper contains a disclosure of AI assistance. The contribution is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
