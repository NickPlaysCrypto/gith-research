# Sharp contraction of Petz metrics under a uniform output eigenvalue bound

nickplayscrypto · Preprint v1 · 16 December 2026 · DOI 10.5281/zenodo.25301666

A quantum channel satisfying $\Phi(\rho)\ge\delta I_d$ in Löwner order for every density matrix $\rho$, with $\delta>0$, can preserve at most $(1-d\delta)^2/(1-(d-2)\delta)$ of the squared length of a small change of state, measured in any normalized symmetric Petz metric. The dimension $d$ is the output dimension. For $d\ge2$ the same two-input construction attains this bound for the entire family. The same conclusion holds for a complex-linear trace-preserving map under this matrix inequality. The inequality implies Hermiticity and positivity of each output on states.

Read the eight-page preprint for the definitions and analytic proof. The statement concerns all density matrices, including rank-one inputs. It has no spectator system. The result addresses the strict-contraction part of Lluis Eriksson's Problem 2 and leaves the continuity question separate. Gu and Polyanskiy's classical Potts coefficient is the same function of the dimension and mixing parameter. See the manuscript references for both sources.

## Check the proof

The Lean files import Mathlib and the local proof only. Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The Zenodo ZIP includes Lake configuration and a SHA256SUMS file covering the proof and dependencies’ configuration. The directory inside the ZIP is named petz-contraction. The separate Ghost in the Harness (GITH) research repository has the same pins at its repository root.

In the extracted Zenodo directory, the default Lake target builds the proof, examples and axiom report. A fresh installation needs internet access for the dependencies. The cache step downloads compiled Mathlib artifacts.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build
```

The GITH edition shares a project at the repository root. From that root run the following commands. They use the same proof and dependency versions.

```sh
lake exe cache get
lake env bash
cd additions/petz-contraction
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o Petz_Proof.olean Petz_Proof.lean
lean Examples.lean
lean Audit.lean
```

The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. Those reports concern logical dependencies. They do not vouch for the statement's scientific interpretation.

## Follow the argument

- `Petz.mixed_iff`, `Petz.g_pos` and `Petz.g_frame` establish the spectral formula, positivity and independence of the eigenbasis.
- `Petz.petz_pointwise` bounds the quadratic form for every faithful input and traceless Hermitian tangent.
- `Petz.sharp_contraction` includes the endpoint identity, the sharp upper bound and strictness.
- `Petz.floor_of_faithful` and `Petz.faithful_contraction` derive strictness when every output on the closed state space is faithful.
- `Petz.optimal_constant` proves simultaneous equality of the contraction coefficients with the upper bound, including positivity of every finite ampliation. The common state and tangent are built by the private lemma named `binary_sharp`.
- `Petz.dimension_bound` proves the dimension constraint. `Petz.bounded_contraction` bounds both sets and places every ratio below the suprema.
- `Petz.uniform_on_tangents` gives a strict common bound without using a supremum in the conclusion.
- `Petz.dimension_three`, `Petz.maximal_floor` and `Petz.interior_identity` are the three corollaries.

The public build checks the proof and reports axioms. For additional author-run checks, SafeVerify matched the fourteen statements to an interface extracted from the completed proof and nanoda 0.4.33 replayed the declarations with a second kernel implementation. The interface and internal receipts are outside this distribution. No external human audited the statements. The supplied source is standalone and contains no admitted results. The SHA-256 of Petz_Proof.lean is `b61f46891a0fd59fb0428938234e4570013185b05b070be72e1c0822e84ff979`.

Examples.lean restates the value 1/12 for a binary-input witness, the zero limit and the interior-only counterexample. These duplicate the named statements in the main file. The singular Choi example, relative entropy bound and depolarizing specialization have analytic proofs. The classification of monotone metrics is background. The kernel checks cover only the fourteen named declarations.

## Rebuild and cite

Run `tectonic manuscript.tex` with a standard TeX bundle. The bibliography is included in the manuscript. The accompanying BibTeX file supplies the thirteen sources for reuse. The Markdown file is the text alternative.

Cite nickplayscrypto, *Sharp contraction of Petz metrics under a uniform output eigenvalue bound*, v1 (2026), doi:10.5281/zenodo.25301666. Please credit the sources of any earlier results you use. AI tools assisted in the derivation, proof development and writing. This work is a preprint.

The original material in this release is offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Dependencies and cited works retain their own licenses.


## Why both endpoints matter

These examples have strictly positive outputs even on pure inputs. They illustrate equation (1). The calculations here are analytic and outside Lean.

**RLD is larger.** Measure a qubit in the standard basis and prepare the qubit states with Bloch vectors $(0,0,4/5)$ and $(3/5,0,0)$. Both prepared states have minimum eigenvalue at least $1/10$. [Eriksson's binary example](https://github.com/lluiseriksson/petz-choquet-contraction-hiai-ruskai-lean4/blob/7f939fcf3f4c4fea8003634de12f366c03145321/paper/main.tex#L488) gives $\eta_{\rm RLD}=25/74>13/50=\eta_{\rm SLD}$.

**SLD is larger.** For the Pauli vector $\sigma$, measure the three effects $E_i=(I+v_i\cdot\sigma)/3$ and return the outcome as a diagonal state. Use $v_\pm=(\pm1/2,0,1/4)$ and $v_3=(0,0,-1/2)$. The vectors sum to zero and each norm is at most $3/5$, so the effects sum to the identity and every outcome has probability at least $2/15$.

Write the input as $(I+t\cdot\sigma)/2$ with $u=|t|<1$ and tangent $h\cdot\sigma/2$. Diagonalizing along $t$ in (2) gives RLD squared length $|h|^2/(1-u^2)$ and SLD squared length $|h|^2+(t\cdot h)^2/(1-u^2)$. The common output squared length is

$$
\frac13\sum_i\frac{(v_i\cdot h)^2}{1+v_i\cdot t}.
$$

Since $\sum_i v_i v_i^\top/3=\operatorname{diag}(1/6,0,1/8)$, the RLD ratio is at most $(1-u^2)/(6(1-3u/5))\le5/27$. The last inequality reduces to $(u-1/3)^2\ge0$. For $t=(0,0,-4/5)$ and $h=(1,0,0)$ the SLD ratio is $5/24>5/27$. This strict comparison needs no optimization of the SLD ratio.
