# Formalization report

## Purpose and scope

This report records how far the Lean formalization covers the numbered results of the paper, and
where the formal statements or arguments differ from the written ones in substance. It is written
for a reader who wants to know what is proved, in what form, and how strongly that is checked. It
does not log every Lean edit.

- **Paper and version:** Igor Kortchemski, *A predator-prey SIR type dynamics on large complete
  graphs with three phase transitions*, arXiv:1312.5678v3. Statements were checked against the TeX
  source of that version. Page numbers below are those of arXiv v3.
- **Publication status:** published, Stochastic Process. Appl. 125 (2015), no. 3, 886–917, DOI
  [10.1016/j.spa.2014.10.005](https://doi.org/10.1016/j.spa.2014.10.005). The journal version uses
  the same numbering of results as arXiv v3, and the three statements corrected below are printed
  in the same way there.
- **Declared formalization scope:** the author's decision. Every numbered result of the paper is in
  scope: Theorems 1–7, Theorem 1.1, Propositions 1.2, 1.3 and 1.4, Lemmas 2.1, 3.1, 4.2, 4.3 and
  4.5 and Corollary 4.4. They make 57 Lean statements: 36 for Theorems 1–7 (one per regime of
  $\lambda$ and per assertion) and 21 for the others (one per part). Definition 4.1 is formalized
  as `IsOe`. Out of scope: the remarks and the unnumbered displays, and a coupled companion of the
  $L^p$ statements (see "Definitions and modelling choices").
- **Lean repository:** `igor-kortchemski/predator-prey-complete-graphs` on GitHub, namespace and
  module `ChaseEscape`. The checks below were run on commit `a7d9401` (December 2026); the later
  commits change documentation only.
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`). No other dependency.

**Outcome.** All 57 statements are proved in Lean. No `sorry` and no custom axiom is used, and the
axioms are the standard `propext`, `Classical.choice` and `Quot.sound`. Three statements are false
as printed and are proved in corrected form: Theorem 4 (ii), Theorem 6 (iii) (the mean) and
Theorem 7 (iii) (the mean and the $L^p$ range); see "Substantive differences" and "Corrections to
the paper". The statements were approved by the author before the proofs were written.

## Result correspondence

Every row has **Coverage: Complete** within the declared scope. The **Form** column reads as
follows:

- **Exact:** same content, up to the representation choices listed in "Definitions and modelling
  choices".
- **Corrected:** the printed statement is false; Lean proves the corrected one, which excludes the
  printed one.
- **Convention:** a point the paper leaves implicit or undefined is given an explicit reading.

All declarations are in the namespace `ChaseEscape`: Theorems 1–7 in
`ChaseEscape/Statements.lean`, the other results in `ChaseEscape/StatementsAux.lean`. The proof
modules are under `ChaseEscape/`.

| # | Paper result | Location (arXiv v3) | Lean declarations | Form | Proof module | Note |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Theorem 1 | p. 3 | [`theorem1_subcritical`](ChaseEscape/Statements.lean#L27), [`theorem1_critical`](ChaseEscape/Statements.lean#L32), [`theorem1_supercritical`](ChaseEscape/Statements.lean#L37) | Exact | `Thm/T1.lean`, from Lemma 2.1 | $E^N_{\mathrm{ext}}$ is `Eext`, $\{S=0\}$ for the final state |
| 2 | Theorem 2 | p. 3 | [`theorem2_i`](ChaseEscape/Statements.lean#L44), [`theorem2_ii`](ChaseEscape/Statements.lean#L50), [`theorem2_iii`](ChaseEscape/Statements.lean#L55) | Exact | `Thm/T2.lean`, `Limit/Sandwich.lean` | (ii) as pointwise limits of $P(S^{(N)}=i)$; (iii) as $P(\lvert S^{(N)}\rvert\ge\varepsilon)\to0$ |
| 3 | Theorem 3 | p. 4 | [`theorem3_i`](ChaseEscape/Statements.lean#L63), [`theorem3_ii`](ChaseEscape/Statements.lean#L70), [`theorem3_iii`](ChaseEscape/Statements.lean#L77) | Exact | `Thm/T3.lean` | (ii) also shows that the limit is a probability measure |
| 4 | Theorem 4 (i), (iii) | pp. 4–5 | [`theorem4_i`](ChaseEscape/Statements.lean#L85), [`theorem4_iii`](ChaseEscape/Statements.lean#L99) | Exact | `Thm/T4.lean` | — |
| 5 | Theorem 4 (ii) | p. 5 | [`theorem4_ii`](ChaseEscape/Statements.lean#L92) | Corrected | `Thm/T4.lean` | Atom $\frac12\delta_0$ added (D1) |
| 6 | Theorem 5 (i) | p. 16 | [`theorem5_i_lp`](ChaseEscape/Statements.lean#L107), [`theorem5_i_mean`](ChaseEscape/Statements.lean#L114), [`theorem5_i_not_lp`](ChaseEscape/Statements.lean#L120), [`theorem5_i_moment_crit`](ChaseEscape/Statements.lean#L126), [`theorem5_i_moment_large`](ChaseEscape/Statements.lean#L132) | Exact | `Thm/T5Aux.lean` | $L^p$ read on the laws (`ConvInLp`) |
| 7 | Theorem 5 (ii), (iii) | p. 16 | [`theorem5_ii_mean`](ChaseEscape/Statements.lean#L139), [`theorem5_ii_moment`](ChaseEscape/Statements.lean#L144), [`theorem5_iii_moment`](ChaseEscape/Statements.lean#L149), [`theorem5_iii_mean`](ChaseEscape/Statements.lean#L155) | Exact | `Thm/T5b.lean` | — |
| 8 | Theorem 6 (i) | p. 17 | [`theorem6_i_below`](ChaseEscape/Statements.lean#L162), [`theorem6_i_at`](ChaseEscape/Statements.lean#L169), [`theorem6_i_above`](ChaseEscape/Statements.lean#L176), [`theorem6_i_lp`](ChaseEscape/Statements.lean#L183) | Exact | `Thm/T6a.lean` | $g=(\sqrt5-1)/2$ is `goldenThreshold` |
| 9 | Theorem 6 (ii) | p. 17 | [`theorem6_ii_lp`](ChaseEscape/Statements.lean#L189), [`theorem6_ii_mean`](ChaseEscape/Statements.lean#L195) | Exact | `Thm/T6b.lean` | — |
| 10 | Theorem 6 (iii) | p. 17 | [`theorem6_iii_lp`](ChaseEscape/Statements.lean#L201), [`theorem6_iii_mean`](ChaseEscape/Statements.lean#L208) | Corrected (mean) | `Thm/T6b.lean` | Constant $\Gamma(1-1/\lambda)$ (D2) |
| 11 | Theorem 7 (i), (ii) | p. 17 | [`theorem7_i_below`](ChaseEscape/Statements.lean#L216), [`theorem7_i_at`](ChaseEscape/Statements.lean#L221), [`theorem7_i_above`](ChaseEscape/Statements.lean#L226), [`theorem7_ii_lp`](ChaseEscape/Statements.lean#L233), [`theorem7_ii_mean`](ChaseEscape/Statements.lean#L239) | Exact | `Thm/T7a.lean`, `Thm/T7b.lean` | (ii) refers to the corrected limit of Theorem 4 (ii) |
| 12 | Theorem 7 (iii) | p. 17 | [`theorem7_iii_lp`](ChaseEscape/Statements.lean#L247), [`theorem7_iii_mean`](ChaseEscape/Statements.lean#L254) | Corrected | `Thm/T7c.lean`, `Thm/T7b.lean` | Range $p<\min(\lambda,\lambda/(\lambda-1))$ (D3), constant $\Gamma(1-1/\lambda)$ (D2) |
| 13 | Theorem 1.1 | p. 7 | [`theorem1_1`](ChaseEscape/StatementsAux.lean#L31) | Convention | `Clocks/Thm11.lean` | Path probabilities of the merged process (D4) |
| 14 | Proposition 1.2 | p. 8 | [`proposition1_2_i`](ChaseEscape/StatementsAux.lean#L39), [`proposition1_2_ii`](ChaseEscape/StatementsAux.lean#L49), [`proposition1_2_iii`](ChaseEscape/StatementsAux.lean#L59), [`proposition1_2_iv`](ChaseEscape/StatementsAux.lean#L72) | Convention | `Clocks/Prop12.lean` | Identities almost surely; (i) up to a null set (D5) |
| 15 | Proposition 1.3 | p. 9 | [`proposition1_3_i`](ChaseEscape/StatementsAux.lean#L79), [`proposition1_3_ii`](ChaseEscape/StatementsAux.lean#L86), [`proposition1_3_iii`](ChaseEscape/StatementsAux.lean#L93) | Exact | `Yule/Prop13i.lean`, `Yule/Prop13.lean` | Yule process built from its individuals' lifetimes (D6) |
| 16 | Proposition 1.4 | p. 9 | [`proposition1_4`](ChaseEscape/StatementsAux.lean#L105) | Exact | `Yule/Prop14.lean` | Borel $B\subseteq\mathbb R$ instead of $[0,\infty]$ (the terminal value is finite almost surely) |
| 17 | Lemma 2.1 | p. 11 | [`lemma2_1`](ChaseEscape/StatementsAux.lean#L116) | Exact | `Est/Lemma21.lean` | — |
| 18 | Lemma 3.1 | p. 12 | [`lemma3_1`](ChaseEscape/StatementsAux.lean#L125) | Convention | `Est/Lemma31.lean` | $N=1$, where $1/\ln 1$ is undefined (D7) |
| 19 | Lemma 4.2 | p. 18 | [`lemma4_2_i`](ChaseEscape/StatementsAux.lean#L141), [`lemma4_2_ii`](ChaseEscape/StatementsAux.lean#L148), [`lemma4_2_iii`](ChaseEscape/StatementsAux.lean#L155), [`lemma4_2_iv`](ChaseEscape/StatementsAux.lean#L164), [`lemma4_2_v`](ChaseEscape/StatementsAux.lean#L173) | Exact | `Est/Lemma42.lean` | Stated on explicit laws (D8); (ii) with `IsOe` (Definition 4.1) |
| 20 | Lemma 4.3 | p. 22 | [`lemma4_3_i`](ChaseEscape/StatementsAux.lean#L188), [`lemma4_3_ii`](ChaseEscape/StatementsAux.lean#L197), [`lemma4_3_iii`](ChaseEscape/StatementsAux.lean#L207) | Exact | `Est/Lemma43.lean` | (ii) as convergence of conditional laws, in distribution and in $L^1$ |
| 21 | Corollary 4.4 | p. 23 | [`corollary4_4`](ChaseEscape/StatementsAux.lean#L216) | Exact | `Est/Cor44.lean` | — |
| 22 | Lemma 4.5 | p. 23 | [`lemma4_5`](ChaseEscape/StatementsAux.lean#L222) | Exact | `Est/Lemma45.lean` | — |

The Comparator check (below) covers all 57 statements.

### How the proofs are organized

The proofs follow the paper's two couplings. The clock model of `ChaseEscape/Clocks.lean` realizes
the death chain $\mathcal S_N$ and the birth chain $\mathcal R$ from two independent sequences of
$\mathrm{Exp}(1)$ variables; Theorem 1.1 identifies the merged process with the jump chain, and
`Clocks/FinalTransfer.lean` transfers its final state to the law `final` used by Theorems 1–7.
Kendall's representation of Yule processes (`Yule/Kendall.lean`) and its transfer to the Yule
process built from individual lifetimes (`Yule/Transfer.lean`) give Propositions 1.3 and 1.4 and
the common probability space (`Limit/CommonSpace.lean`) on which the almost-sure limits of
Section 2 are taken. The estimates of Section 4 (`Est/`) give the moment bounds, and the law-level
statements are deduced by transfer lemmas (`Prob/LawLpTransfer.lean`, `Prob/LawLpNeg.lean` for
the negative $L^p$ assertions). Theorem 7 (ii), (iii) is deduced from Theorems 5 and 6 through
$S^{(N)}+I^{(N)}+R^{(N)}=N+2$, as in the paper, with the moments of $S^{(N)}/N^{1/\lambda}$ taken
into account for the corrected range. Everything is proved in this repository from Mathlib.

## Definitions and modelling choices

These are representation choices. They do not change what the paper states, except where a later
difference says so.

- **The process as a jump chain.** A state is `(s, i, r) : ℕ × ℕ × ℕ`. `step λ` moves from a state
  with $s,i>0$ to $(s-1,i+1,r)$ with probability $\lambda s/(\lambda s+r)$ and to $(s,i-1,r+1)$
  otherwise; other states are absorbing. This is the embedded jump chain of the continuous-time
  process on $K_{N+2}$, whose counts form a Markov chain with infection rate $\lambda si$ and
  recovery rate $ri$. `final λ N` is the law of the chain after $2N$ steps from $(N,1,1)$, which is
  its absorbing state (the chain is absorbed after at most $2N-1$ steps). Theorems 1–7 are about
  the final state only, and its law is that of the stopped continuous-time process. For $\lambda\le0$,
  which no statement uses, every state is declared absorbing.
- **Observables.** `prob λ N A`, `expect λ N f` and `lawOf λ N f` are the probability, the
  expectation and the law of an observable of the final state; `S`, `I`, `R` are the coordinates and
  `Eext` is $\{S=0\}$.
- **Modes of convergence.** `ConvInDist` is weak convergence of laws on $\mathbb R$. "The
  convergence holds in $L^p$" is `ConvInLp p`: convergence in distribution, finite $p$-th absolute
  moments of every law and of the limit, and convergence of the $p$-th absolute moments. For
  $p\ge1$ this is equivalent to $L^p$ convergence of random variables with these laws on some
  common space (Skorokhod's representation and Vitali's theorem); that equivalence is not proved
  here, and a coupled companion statement is out of scope. Convergence in probability to $0$ is
  stated as $P(\lvert X_N\rvert\ge\varepsilon)\to0$ for every $\varepsilon>0$.
- **Limit laws.** `powExpLaw λ` is the law of $\mathrm{Exp}(1)^\lambda$. `expOfPowExpLaw λ` is
  $\mathrm{Exp}(\mathrm{Exp}(1)^{1/\lambda})$, realized as the law of $X/E^{1/\lambda}$ for
  independent $\mathrm{Exp}(1)$ variables $X$, $E$. `recoveredCriticalMeasure` and
  `infectedCriticalMeasure` are $\frac12\delta_1+(1+x)^{-2}\mathbf 1_{[0,1]}dx$ and
  $\frac12\delta_0+(2-x)^{-2}\mathbf 1_{[0,1]}dx$; the statements that use them assert the existence
  of a probability measure equal to them, so that they also prove that these have mass $1$.
- **The clock model.** `clockMeasure` is the law of two independent sequences of independent
  $\mathrm{Exp}(1)$ variables. `sigma λ N i` $=\sigma_N(i)$ is the sum of the gaps
  $\omega_1(m)/(\lambda(m+1))$ for $N-i\le m<N$, so that the same Yule process of parameter $\lambda$
  serves for every $N$, as in the paper's coupling; `rho i` $=\rho(i)$ is the sum of the gaps
  $\omega_2(k)/(k+1)$ for $k<i$. `sbar`, `sN` and `rProc` are $\bar{\mathcal S}_N(t)$,
  $\mathcal S_N(t)$ and $\mathcal R(t)$. `mergePath` is the merged process, read by its successive
  states, and `stopTime` is its absorption time $T$.
- **Yule and Poisson processes.** `yuleAlive`, `yuleJump` and `yuleProc` build a Yule process of
  parameter $\lambda$ from the $\mathrm{Exp}(\lambda)$ lifetimes of its individuals (`yuleMeasure`),
  as in Section 1.2: at each split the individual with the smallest death time is replaced by two
  new ones. `yuleTerminal` is $\lim_t e^{-\lambda t}Y_t$. `poissonProc` is the Poisson process of
  intensity $1$ built from its $\mathrm{Exp}(1)$ gaps (`poissonGapMeasure`). Counts use `Set.ncard`,
  which is $0$ on an infinite set; this happens only on a null set.
- **Section 4 laws.** `tauLaw N` is $\mathrm{Gamma}(N,1)$, the law of $\tau_N$, used for $N\ge1$;
  `pairLaw` is the law of two independent $\mathrm{Exp}(1)$ variables $(\mathcal E,\bar{\mathcal E})$
  and `eventUV` the event of Lemma 4.3. Poisson variables are given by Mathlib's `poissonMeasure`.
- **Definition 4.1.** `IsOe x` says that there are real $\varepsilon,c,C>0$ with
  $x_n\le Ce^{-cn^\varepsilon}$ for every $n\ge1$; the exponent $n^\varepsilon$ is the real power.
  The paper states the definition for positive sequences; `IsOe` is the bound predicate on any real
  sequence.
- **The parameter.** $\lambda$ is written `lam`, and $(\sqrt5-1)/2$ is `goldenThreshold`.

## Substantive differences

### D1: Theorem 4 (ii), the limit law (corrected)

- **Paper:** $I^{(N)}/N\Rightarrow(2-x)^{-2}\mathbf 1_{[0,1]}(x)dx$ (display (5), p. 5).
- **Formalization:** $I^{(N)}/N\Rightarrow\frac12\delta_0+(2-x)^{-2}\mathbf 1_{[0,1]}(x)dx$.
- **Reason:** the printed density has total mass $\frac12$, so it is not a probability measure. The
  atom at $0$ carries the event that the infection dies out, whose probability tends to $\frac12$ by
  Theorem 1. The paper's proof yields the corrected law.
- **Classification:** error in the paper (statement). **Effect:** the corrected statement; Theorem
  7 (ii) refers to it.

### D2: Theorems 6 (iii) and 7 (iii), the constant (corrected)

- **Paper:** $E[R^{(N)}]\sim N^{1/\lambda}/\Gamma(1-1/\lambda)$ and
  $N-E[I^{(N)}]=N^{1/\lambda}/\Gamma(1-1/\lambda)+o(N^{1/\lambda})$ for $\lambda>1$ (p. 17).
- **Formalization:** the constant is $\Gamma(1-1/\lambda)$, the mean of
  $\mathrm{Exp}(\mathrm{Exp}(1)^{1/\lambda})$. Theorem 7 (iii) is stated as
  $N-E[I^{(N)}]=\Gamma(1-1/\lambda)N^{1/\lambda}+o(N^{1/\lambda})$.
- **Reason:** the moments of the limit are $E[V^s]=\Gamma(1+s)\Gamma(1-s/\lambda)$ for
  $-1<s<\lambda$; the remark after Theorem 3 prints the quotient $\Gamma(1+s)/\Gamma(1-s/\lambda)$.
- **Classification:** error in the paper (statement). **Effect:** the corrected statements; since
  $\Gamma(1-1/\lambda)>1$, they exclude the printed ones.

### D3: Theorem 7 (iii), the $L^p$ range (corrected)

- **Paper:** for $p\ge1$, (6) holds in $L^p$ if and only if $p<\lambda$ (p. 17).
- **Formalization:** if and only if $p<\min(\lambda,\lambda/(\lambda-1))$.
- **Reason:** with probability $1/(\lambda N+1)$ the first event is a recovery, and then
  $(N-I^{(N)})/N^{1/\lambda}=N^{1-1/\lambda}$; this contributes about $N^{p(1-1/\lambda)-1}/\lambda$
  to the $p$-th moment, which does not tend to $0$ when $p\ge\lambda/(\lambda-1)$. The two ranges
  agree for $1<\lambda\le2$ and differ for $\lambda>2$.
- **Classification:** error in the paper (statement). **Effect:** the corrected statement; for
  $\lambda>2$ it shows that the printed one fails for $\lambda/(\lambda-1)\le p<\lambda$.

### D4: Theorem 1.1, form

The paper states the equality in law of $(\mathcal S_N(T_i),\mathcal R(T_i))$ and of the
continuous-time process at its jump times. The Lean statement gives, for every sequence of states
$w$, the probability that the merged process of the clock model follows $w_0,\dots,w_{2N}$, padded
by its absorbing state after the stopping time: it equals the probability of that path under the
jump chain started from $(N,1,1)$. The third coordinate is $N+2-\mathcal S_N-\mathcal R$. Stated
for $N\ge1$. **Classification:** formalization choice. **Effect:** none on the content.

### D5: Proposition 1.2, almost-sure identities

The paper states that two events are the same and that identities hold on events. The Lean
statements hold up to null sets (ties between clocks, explosion): (i) gives the equality of the
events up to a null set and of their probabilities, and (ii)–(iv) hold almost surely. In (iii) the
absorption time is the infimum of the crossing times. **Classification:** formalization choice.
**Effect:** none.

### D6: Yule processes

The paper takes the Yule process as given, with individual $\mathrm{Exp}(\lambda)$ lifetimes and
binary splitting. Lean builds it recursively from the lifetimes, and Proposition 1.3 (i) (the gaps
between births are independent, the $i$-th with law $\mathrm{Exp}(\lambda i)$) is a theorem about
this construction. The clock model uses the gap laws of Proposition 1.3 (i) directly in `sigma`;
no declaration links `sigma` to `yuleJump`. **Classification:** formalization choice. **Effect:**
none.

### D7: Lemma 3.1 at $N=1$

The interval $[\rho(2),\min(\rho(N)-1/\ln N,\sigma_N(N))]$ is undefined for $N=1$. Lean's
convention $1/\ln1=0$ makes it $[\rho(2),\min(\rho(1),\sigma_1(1))]$, empty almost surely since
$\rho(1)<\rho(2)$ almost surely. The constant $C$ is uniform in $N\ge1$. **Classification:**
convention. **Effect:** none.

### D8: Lemma 4.2, explicit laws

Lemma 4.2 is stated on explicit laws: $\tau_N$ by $\mathrm{Gamma}(N,1)$ (`tauLaw`), $\mathcal P_s$
by the Poisson law of parameter $s$, and $(\tau_N,\mathcal E)$ in (iv) by a product law. In (v) the
integrability of $(1+\mathcal P_s)^r$ is part of the statement. **Classification:** formalization
choice. **Effect:** none.

### D9: Range of the parameters

Every statement assumes $\lambda>0$ as the paper does, and the results about the clock model,
Theorem 1.1 and Proposition 1.2 assume $N\ge1$. **Classification:** formalization choice.
**Effect:** none.

### Errors in cited works

No error in a work cited by the paper was recorded within the reviewed scope.

## Corrections to the paper

The corrections below were found by analysing and auditing the paper. Items 1–3 were confirmed
by GPT-6.3 Astra and by an independent Claude Opus audit, which also computed the exact law of the
final state by dynamic programming up to $N=4000$; the corrected statements are proved in Lean and
exclude the printed ones. The other items were found by the audits and are not checked by Lean. All
are also in the published version. Whether and how they are published is the author's decision.
Page numbers are those of arXiv v3.

1. **Theorem 4 (ii)** (display (5), p. 5): the limit is $\frac12\delta_0+(2-x)^{-2}\mathbf
   1_{[0,1]}(x)dx$ (D1).
2. **Theorems 6 (iii) and 7 (iii)** (p. 17): the constant $1/\Gamma(1-1/\lambda)$ should be
   $\Gamma(1-1/\lambda)$ (D2). **Remark after Theorem 3** (p. 4): the moments of
   $\mathrm{Exp}(\mathrm{Exp}(1)^{1/\lambda})$ are $\Gamma(1+s)\Gamma(1-s/\lambda)$, not
   $\Gamma(1+s)/\Gamma(1-s/\lambda)$.
3. **Theorem 7 (iii)** (p. 17): the $L^p$ range is $p<\min(\lambda,\lambda/(\lambda-1))$ (D3). The
   proof of Theorem 7 (p. 24) does not control $S^{(N)}/N^{1/\lambda}$ in $L^p$.
4. **Introduction** (p. 2): the probability that no susceptible individual remains tends to $0$ if
   and only if $\lambda<1$, not $\lambda>1$ (Theorem 1).
5. **Introduction** (p. 5) **and proof of Theorem 6 (i)** (p. 26, three times): the threshold
   "$(1-\sqrt5)/2$" should be $(\sqrt5-1)/2$. In the same proof, "$E[I^{(N)}]=o(N^{1/\lambda})$"
   should be $o(N^{1-\lambda})$.
6. **Introduction, "Techniques"** (p. 6): Kendall's representation uses a Poisson process of
   parameter $1$ and the clock $\mathcal E(e^{\lambda t}-1)$, as in Section 1.2 and Proposition 1.4,
   not a Poisson process of parameter $\lambda$ and $\mathcal E(e^t-1)$.
7. **Proof of Theorem 3** (p. 15): the almost-sure limit of $\sigma_N(N)-\rho(N)$ for $\lambda=1$ is
   $\ln(\mathcal E/\bar{\mathcal E})$, not $\ln(\bar{\mathcal E}/\mathcal E)$; the event used next
   is correct.
8. **Proof of Lemma 4.2 (v)** (p. 18): the bound $E[\mathcal P_s^r]\le c_rs^r$ fails as $s\to0$;
   the statement, with $1+s^r$, holds.
9. **Proof of Theorem 5 (ii)** (p. 21): the factor $2E[G']$ should be $\frac12E[G']$ (twice); the
   conclusion $E[S^{(N)}]\to2$ holds.
10. **Proof of Theorem 6 (ii)** (p. 21): "$R^{(N)}\le N$" fails ($R^{(N)}=N+1$ is possible when the
    infection dies out); $R^{(N)}\le N+1$ suffices.
11. **Proof of Lemma 4.3 (iii)** (p. 23): the exponent $\lambda$ should be $1/\lambda$, as in the
    statement.
12. **Proof of Lemma 4.5** (p. 24): the first death rate is $\lambda N$, not $N$, the factor
    $1/\lambda$ before the logarithm is missing, and $\rho(1)$ is replaced by the Poisson gap
    $\tau_1$. The lemma holds.
13. **Proof of Lemma 2.1** (Section 5.1, p. 26, case $\lambda=1$): the ratio of
    $\ln(1+\tau_N/\mathcal E)$ and $\ln(1+\bar\tau_N/\bar{\mathcal E})$ tends to $1$, not to
    $\bar{\mathcal E}/\mathcal E$; their difference tends to $\ln(\bar{\mathcal E}/\mathcal E)$,
    which gives the reduction to $\bar{\mathcal E}>\mathcal E$ made next.

## Verification and assumptions

All items concern commit `a7d9401` (December 2026; later commits change documentation only), with Lean `v4.35.0` and Mathlib `56a0058…`,
pinned in `lake-manifest.json`.

- **Build:** `lake build --wfail ChaseEscape Solution` succeeds with no warning; `lake build
  Challenge` succeeds, with warnings only for the deliberate holes. **passed**
- **Axioms:** the axiom closure of each of the 57 statements is `propext`, `Classical.choice` and
  `Quot.sound`, with no `sorryAx`. **passed**
- **Semantic dependencies:** the statements rest on `State`, `S`, `I`, `R`, `pInf`, `coin`,
  `step`, `stepIter`, `final`, `finalLaw`, `lawOf`, `prob`, `expect`, `Eext`, `ConvInDist`,
  `ConvInLp`, `expOne`, `powExpLaw`, `expOfPowExpLaw`, `recoveredCriticalMeasure`,
  `infectedCriticalMeasure` and `goldenThreshold` (`Defs.lean`), on `clockMeasure`, `sigma`, `rho`,
  `sbar`, `sN`, `rProc`, `mergeStep`, `mergePath`, `mergeFinal`, `stopTime`, `yuleAlive`,
  `yuleJump`, `yuleProc`, `yuleMeasure`, `yuleTerminal`, `poissonGapMeasure`, `poissonProc` and
  `IsOe` (`Clocks.lean`), on `tauLaw`, `pairLaw` and `eventUV` (`StatementsAux.lean`), and on
  Mathlib's exponential, Gamma and Poisson laws, product measures, `Real.Gamma` and asymptotic
  notation.
- **Statement preservation:**
  - *Approval:* the author approved the 36 statements of Theorems 1–7, with the three corrections,
    after two statement audits (a Claude Sonnet agent and GPT-6.2 Sol), a review by GPT-6.3 Astra
    and blind read-backs by Claude Sonnet agents; then the 21 other statements, after the same
    audits and review, and read-backs of the changes made at review. None found a mismatch; the
    reviews' remarks are recorded above (D4–D8).
  - *Definition 4.1:* `IsOe` was first written with an exponent that Lean elaborated as a natural
    number, which made Lemma 4.2 (ii) false. The definition was corrected to a real exponent,
    reviewed by GPT-6.3 Astra and approved by the author, and the Challenge and the freeze record
    were updated with it.
  - *Freeze:* the statements, the definitions, the Challenge and `comparator.json` were frozen
    before the proofs, and checked at each merge of a proof, together with the axioms.
  - *Replay by outsiders:* the freeze records are not in the repository, so outsiders cannot
    currently replay these checks. **passed (internal)**
- **Source-fidelity review:** the audits and the review above found every statement faithful, with
  the corrections D1–D3 and the conventions D4–D8. **passed**
- **Proof re-audit:** the proofs of Theorems 1–7, Theorem 1.1 and Propositions 1.2–1.4 were read
  in full against the paper by agents of the family that did not write them (Kimi K3.1 Pro for
  the GPT-6.2 Sol proofs, GPT-6.2 Sol for the Kimi proofs), looking for vacuity, junk values,
  altered local definitions and unused hypotheses. All passed. Unused hypotheses, kept to match
  the paper: `1 ≤ N` in Theorem 1.1 and Proposition 1.2 (ii)–(iv) (the identities also hold for
  `N = 0`) and `StrictMono t` in Proposition 1.4. This is an agent review, not a human one.
  **passed**
- **Comparator:** run locally with `scripts/local_compare.py`; this is **not an official Palomar
  report**.
  - Configuration `comparator.json`: the 57 statements and four facts used inside definitions
    (`pInf_nonneg`, `pInf_le_one`, `coin._proof_1`, `expOne._proof_1`); no definition hole.
  - Permitted axioms: `propext`, `Quot.sound` and `Classical.choice`. NanoDa enabled.
  - `Challenge.lean` (745 lines) imports only Mathlib.
  - Outcome: statements and reachable constants match; only permitted axioms occur.
  - **passed (local)**
- **Kernel replay:** `leanchecker` and NanoDa ran on the Solution export with no error output.
  **passed**.
- **Palomar preflight (the submitter's):** the official full mechanical preflight (pipeline
  `e54accd`, profile `palomar-standard-v1`) passed on commit `b081a3e` in December 2026: build,
  statement comparison, permitted axioms, and acceptance by the Lean kernel, con-ron and NanoDa
  ([run](https://github.com/igor-kortchemski/predator-prey-complete-graphs/actions/runs/49669463115)). Its one warning: the Challenge (745 lines, 40 KiB) exceeds the preferred
  review size. This is distinct from Palomar's own verification of a submitted commit. **passed**

Building and kernel checking show that the Lean statements are proved from the listed axioms.
They do not show that the statements say what the paper says, and a Challenge and a Solution can
share a misreading of the paper. That is why the statement audits and the author's approval matter.
Lean does not check the paper's written proofs; the slips listed under "Corrections to the paper"
were found by reading the paper and by the audits, not by Lean, and a Lean proof does not repair
them.

## How the formalization was produced

**Human decisions.** Igor Kortchemski, the paper's author, made the following decisions: the scope
(every numbered result; the remarks excluded); the encoding of the process by its jump chain; the
reading of "the convergence holds in $L^p$" on the laws, without a coupled companion statement; the
construction of the Yule process from individual lifetimes; the three corrected statements and the
corrected `IsOe`; and the approval of all 57 statements before the proofs started.

**AI assistance, by role:**

- *Coordination, definitions, statement drafting and integration:* Claude Opus 5.5 (Anthropic), in
  Claude Code.
- *Analysis of the paper:* GPT-6.3 Astra (OpenAI), audited by Claude Opus 5.5; proof plan by Claude
  Sonnet 5.5.
- *Comparator Challenge:* Claude Opus 5.5, as a background worker.
- *Lean proofs:* Kimi K3.1 Pro (Moonshot AI, through Open Math OS) for the jump chain, Proposition
  1.2, Proposition 1.4, Lemma 4.2, Theorem 2 (i), (ii), Theorem 5 (ii), (iii), Theorem 7 (i), (ii)
  and the mean in Theorem 7 (iii), and part of the probability toolkit; GPT-6.2 Sol (OpenAI) for
  the clock model, Theorem 1.1, Proposition 1.3, Lemmas 2.1, 3.1, 4.3 and 4.5, Corollary 4.4,
  Theorem 1, Theorem 2 (iii), Theorems 3 and 4, Theorem 5 (i), Theorem 6 and the $L^p$ range in
  Theorem 7 (iii).
- *Statement audits, review and read-backs:* Claude Sonnet 5.5, GPT-6.2 Sol and GPT-6.3 Astra.
- *This report:* Claude Opus 5.5.

No transcripts are included. The Lean kernel checks the proofs; no human line-by-line review of
the proofs is claimed.

## Unresolved coverage or correspondence obligations

No coverage obligation remains: all 57 statements are proved. What remains open:

1. **The written proofs.** Lean does not check the paper's arguments. The slips found are listed
   under "Corrections to the paper".
2. **The $L^p$ reading.** The equivalence of `ConvInLp` with $L^p$ convergence on a common space is
   standard but not proved here.
3. **Palomar:** the submitter's full preflight passed on `b081a3e`; nothing has been submitted yet.
