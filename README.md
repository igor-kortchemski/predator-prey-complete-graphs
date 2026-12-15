# A predator-prey SIR type dynamics on large complete graphs with three phase transitions

[![CI](https://github.com/igor-kortchemski/predator-prey-complete-graphs/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/predator-prey-complete-graphs/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

A local run of the Comparator tools (statement comparison, axiom check, `leanchecker` and NanoDa
replay, with `scripts/local_compare.py`) passed on commit `a7d9401` (December 2026); the later
commits change documentation only. The submitter's full Palomar preflight (mode `full`, pipeline `e54accd`), distinct
from Palomar's own verification of a submitted commit, passed on commit `b081a3e` in December 2026
([run](https://github.com/igor-kortchemski/predator-prey-complete-graphs/actions/runs/49669463115)); the later commits change documentation only. The CI badge above shows the build of the
current `main`.

Lean 4 formalization of *A predator-prey SIR type dynamics on large complete graphs with three
phase transitions* by Igor Kortchemski ([arXiv:1312.5678v3](https://arxiv.org/abs/1312.5678v3)),
published in *Stochastic Process. Appl.* 125 (2015), no. 3, 886–917,
[doi:10.1016/j.spa.2014.10.005](https://doi.org/10.1016/j.spa.2014.10.005), with the same
numbering of results. **Every numbered result of the paper is proved: Theorems 1–7, Theorem 1.1,
Propositions 1.2–1.4, Lemmas 2.1, 3.1, 4.2, 4.3 and 4.5 and Corollary 4.4 (57 Lean statements,
one for each part or regime). Theorems 4 (ii), 6 (iii) and 7 (iii) are proved in corrected form.
The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`
outside the Challenge.** Links: [statements](ChaseEscape/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

In the chase–escape process on the complete graph $K_{N+2}$ with infection rate $\lambda>0$, each
infected vertex infects each susceptible vertex at rate $\lambda$ and each recovered vertex makes
each infected vertex recover at rate $1$. It starts with $N$ susceptible, one infected and one
recovered vertex, and stops when no susceptible or no infected vertex remains; $(S^{(N)},I^{(N)},R^{(N)})$
is its final state and $E^N_{\mathrm{ext}}=\{S^{(N)}=0\}$. $\mathrm{Exp}(1)$ variables are
independent, $\mathrm{Exp}(\mathrm{Exp}(1)^{1/\lambda})$ is an exponential variable with independent
random rate $\mathrm{Exp}(1)^{1/\lambda}$, and $g=(\sqrt5-1)/2$.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 (p. 3) | [`theorem1_subcritical`](ChaseEscape/Statements.lean#L27), [`_critical`](ChaseEscape/Statements.lean#L32), [`_supercritical`](ChaseEscape/Statements.lean#L37) | $P(E^N_{\mathrm{ext}})\to0$, $1/2$, $1$ for $\lambda<1$, $\lambda=1$, $\lambda>1$ |
| Theorem 2 (p. 3) | [`theorem2_i`](ChaseEscape/Statements.lean#L44), [`_ii`](ChaseEscape/Statements.lean#L50), [`_iii`](ChaseEscape/Statements.lean#L55) | $S^{(N)}/N^{1-\lambda}\Rightarrow\mathrm{Exp}(1)^\lambda$ for $\lambda<1$; $P(S^{(N)}=i)\to2^{-i-1}$ for $\lambda=1$; $S^{(N)}\to0$ in probability for $\lambda>1$ |
| Theorem 3 (p. 4) | [`theorem3_i`](ChaseEscape/Statements.lean#L63), [`_ii`](ChaseEscape/Statements.lean#L70), [`_iii`](ChaseEscape/Statements.lean#L77) | $(N-R^{(N)})/N^{1-\lambda}\Rightarrow\mathrm{Exp}(1)^\lambda$; $R^{(N)}/N\Rightarrow\frac12\delta_1+(1+x)^{-2}\mathbf 1_{[0,1]}dx$; $R^{(N)}/N^{1/\lambda}\Rightarrow\mathrm{Exp}(\mathrm{Exp}(1)^{1/\lambda})$ |
| Theorem 4 (p. 4), (ii) corrected | [`theorem4_i`](ChaseEscape/Statements.lean#L85), [`_ii`](ChaseEscape/Statements.lean#L92), [`_iii`](ChaseEscape/Statements.lean#L99) | $I^{(N)}\to0$ in probability; $I^{(N)}/N\Rightarrow\frac12\delta_0+(2-x)^{-2}\mathbf 1_{[0,1]}dx$; $(N-I^{(N)})/N^{1/\lambda}\Rightarrow\mathrm{Exp}(\mathrm{Exp}(1)^{1/\lambda})$ |
| Theorem 5 (i) (p. 16) | [`theorem5_i_lp`](ChaseEscape/Statements.lean#L107) and four more | $\lambda<1$: (1) holds in $L^p$ for $1\le p<1/\lambda$, not in $L^{1/\lambda}$; $E[S^{(N)}]\sim\Gamma(\lambda+1)N^{1-\lambda}$; the moments of order $1/\lambda$ and $p>1/\lambda$ |
| Theorem 5 (ii), (iii) (p. 16) | [`theorem5_ii_mean`](ChaseEscape/Statements.lean#L139) and three more | $\lambda=1$: $E[S^{(N)}]\to2$, $E[(S^{(N)})^p]\sim N^{p-1}$ ($p>1$); $\lambda>1$: $E[S^{(N)}]\to1/\lambda$, $E[(S^{(N)})^p]\sim N^{p-1}/\lambda$ ($p\ge1$) |
| Theorem 6 (i) (p. 17) | [`theorem6_i_below`](ChaseEscape/Statements.lean#L162), [`_at`](ChaseEscape/Statements.lean#L169), [`_above`](ChaseEscape/Statements.lean#L176), [`_lp`](ChaseEscape/Statements.lean#L183) | $N-E[R^{(N)}]$ is $\sim\Gamma(\lambda+1)N^{1-\lambda}$ for $\lambda<g$, $\sim\frac12\Gamma(1+1/\lambda)N^{2-1/\lambda}$ for $g<\lambda<1$, and the sum of both at $\lambda=g$; (2) holds in $L^1$ iff $\lambda<g$ |
| Theorem 6 (ii), (iii) (p. 17), (iii) corrected | [`theorem6_ii_lp`](ChaseEscape/Statements.lean#L189) and three more | $\lambda=1$: (3) in every $L^p$, $E[R^{(N)}]\sim\ln(2)N$; $\lambda>1$: (4) in $L^p$ iff $p<\lambda$, $E[R^{(N)}]\sim\Gamma(1-1/\lambda)N^{1/\lambda}$ |
| Theorem 7 (p. 17), (iii) corrected | [`theorem7_i_below`](ChaseEscape/Statements.lean#L216) and six more | $E[I^{(N)}]\to0$ for $\lambda<\frac12$, $\to1$ at $\frac12$, $\sim\frac12\Gamma(1+1/\lambda)N^{2-1/\lambda}$ on $(\frac12,1)$, $\sim(1-\ln2)N$ at $1$; $\lambda>1$: (6) in $L^p$ iff $p<\min(\lambda,\lambda/(\lambda-1))$, $N-E[I^{(N)}]=\Gamma(1-1/\lambda)N^{1/\lambda}+o(N^{1/\lambda})$ |
| Theorem 1.1 (p. 7) | [`theorem1_1`](ChaseEscape/StatementsAux.lean#L31) | merging the jumps of a death chain $\mathcal S_N$ (from $N$, rate $\lambda$ per individual) and an independent birth chain $\mathcal R$ (from $1$, rate $1$ per individual) gives, up to absorption, the jump chain of the chase–escape process (Athreya–Karlin embedding) |
| Propositions 1.2–1.4 (pp. 8–9) | [`proposition1_2_i`](ChaseEscape/StatementsAux.lean#L39), …, [`proposition1_4`](ChaseEscape/StatementsAux.lean#L105) | $E^N_{\mathrm{ext}}$ and the final state read on the two clocks; gaps, marginals and terminal value of a Yule process; Kendall's representation by a Poisson process |
| Lemmas 2.1–4.5 (pp. 11–23) | [`lemma2_1`](ChaseEscape/StatementsAux.lean#L116), …, [`lemma4_5`](ChaseEscape/StatementsAux.lean#L222) | the estimates of Sections 2–4, including Corollary 4.4: $P(\sigma_N(N)<\rho(N))\sim\Gamma(1+1/\lambda)N^{1-1/\lambda}$ for $\lambda<1$ |

Three statements are false as printed and are proved in corrected form: the limit in Theorem 4 (ii)
has an atom $\frac12\delta_0$ (the printed density has mass $\frac12$); the constant in Theorems
6 (iii) and 7 (iii) is $\Gamma(1-1/\lambda)$, not $1/\Gamma(1-1/\lambda)$; and the $L^p$ range in
Theorem 7 (iii) is $p<\min(\lambda,\lambda/(\lambda-1))$, smaller than the printed $p<\lambda$ when
$\lambda>2$. The process is encoded by its embedded jump chain on $(S,I,R)$, whose state at
absorption has the law of the final state. "The convergence holds in $L^p$" is read on the laws
(`ConvInLp`: convergence in distribution, finite $p$-th moments and convergence of $p$-th moments),
which for $p\ge1$ is equivalent to $L^p$ convergence of some coupling; that equivalence is not proved
here. The $\mathrm{oe}(N)$ of Definition 4.1 is `IsOe`, with a real exponent $\varepsilon>0$, and the
Yule process is built from its individuals' $\mathrm{Exp}(\lambda)$ lifetimes. The remarks are not
formalized. The [correspondence record](FORMALIZATION_REPORT.md) maps all 57 statements to Lean and
lists the encodings and the
[corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

## Where to start

- [Challenge.lean](Challenge.lean): the 57 statements with every definition they reach, importing
  only Mathlib. Its `sorry`s are deliberate holes, filled by [Solution.lean](Solution.lean): the 57
  statements and four facts used inside definitions (`pInf_nonneg`, `pInf_le_one`,
  `coin._proof_1`, `expOne._proof_1`).
- [Statements.lean](ChaseEscape/Statements.lean): Theorems 1–7, with the definitions of
  [Defs.lean](ChaseEscape/Defs.lean) (jump chain, final state, limit laws, `ConvInDist`, `ConvInLp`).
- [StatementsAux.lean](ChaseEscape/StatementsAux.lean): the other numbered results, on the clock
  model, Yule and Poisson processes of [Clocks.lean](ChaseEscape/Clocks.lean).
- The proofs: [Thm/](ChaseEscape/Thm) (Theorems 1–7), [Clocks/](ChaseEscape/Clocks) (Theorem 1.1,
  Proposition 1.2), [Yule/](ChaseEscape/Yule) (Propositions 1.3, 1.4), [Est/](ChaseEscape/Est)
  (Lemmas and Corollary 4.4), with [Limit/](ChaseEscape/Limit), [Prob/](ChaseEscape/Prob),
  [Chain/](ChaseEscape/Chain) and [Calc/](ChaseEscape/Calc) as support.

## Verify

The project pins Lean `v4.35.0` and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`); all dependencies are locked in
[lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/predator-prey-complete-graphs.git
cd predator-prey-complete-graphs
lake exe cache get
lake build --wfail ChaseEscape Solution
```

Do not run `lake update`. To print the axioms of the 57 statements (each should list only
`propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import ChaseEscape'
  grep -ohE '^theorem [a-z0-9_]+' ChaseEscape/Statements.lean ChaseEscape/StatementsAux.lean |
    sed 's/^theorem /#print axioms ChaseEscape./'; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder (a relative path is taken from the current directory) must lie
outside the checkout and be new or empty. The script builds `Challenge` and `Solution`, exports
both with the toolchain's `leanexport`, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, replays the Solution
in `leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the
Challenge and checks the axioms of the 57 statements; it does not run Comparator. To browse the
code, open the cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, the
author of the paper, who set the scope, chose the encodings and approved the 57 statements,
including the three corrections, before any proof was written. Claude Code with Claude Opus 5.5
coordinated, drafted the definitions and statements and integrated the work; a Claude Opus worker
wrote the Challenge. Kimi K3.1 Pro (through Open Math OS) and GPT-6.2 Sol wrote the proofs.
GPT-6.3 Astra analysed the paper and reviewed the statements, a Claude Opus agent audited that
analysis, and Claude Sonnet agents and GPT-6.2 Sol audited the statements, with blind read-backs by
Claude Sonnet agents. The statements were then frozen and checked at each merge. The Lean kernel
checks the proofs; the proofs of the main results were also read in full by agents of the other
model family. No human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/predator-prey-complete-graphs/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
