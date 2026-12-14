module

public import ChaseEscape.Clocks
public import ChaseEscape.Statements
import ChaseEscape.Proofs

/-!
# The other numbered results: Theorem 1.1, Propositions 1.2 to 1.4, Lemmas 2.1, 3.1, 4.2,
# 4.3, 4.5 and Corollary 4.4

They are stated on the clock model of `ChaseEscape.Clocks` (`clockMeasure`, `sigma`, `rho`,
`sbar`, `rProc`, `mergePath`), on a Yule process built from its individuals' lifetimes
(`yuleMeasure`, `yuleProc`), on the Poisson process (`poissonProc`), or on explicit laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

namespace ChaseEscape

/-! ## Section 1: decoupling -/

/-- Theorem 1.1, in the jump-chain encoding: the successive states
`(s, i, r) = (𝒮_N(T_n), N + 2 - 𝒮_N(T_n) - ℛ(T_n), ℛ(T_n))` of the merged clock model, padded by
the absorbing state after the stopping time, up to step `2N`, have the law of the jump chain
started from `(N, 1, 1)`: for every sequence of states `w`, the probability that the merged process
follows `w 0, …, w (2N)` is the probability of that path under `step`. (The paper states the
equality in law of `(𝒮_N(T_i), ℛ(T_i))` and the continuous-time process at its jump times.) -/
theorem theorem1_1 (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) (w : ℕ → State) :
    clockMeasure {ω | ∀ n ≤ 2 * N, mergePath lam N n ω = w n} =
      (if w 0 = (N, 1, 1) then 1 else 0) *
        ∏ n ∈ Finset.range (2 * N), step lam (w n) (w (n + 1)) := by
  exact ChaseEscape.Clocks.theorem1_1_proof lam h0 N hN w

/-- Proposition 1.2 (i): the event `E_ext^N` coincides up to a null set (the paper says: is the same event) with
`{𝒮̄_N(t) ≥ ℛ(t) - 1 for every 0 ≤ t ≤ σ_N(N)}`; in particular their probabilities agree. -/
theorem proposition1_2_i (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    {ω | S (mergeFinal lam N ω) = 0} =ᵐ[clockMeasure]
      {ω | ∀ t ∈ Set.Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1} ∧
    prob lam N Eext =
      clockMeasure.real {ω | ∀ t ∈ Set.Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1} :=
  by exact ⟨ChaseEscape.Clocks.proposition1_2_i_event lam h0 N hN, ChaseEscape.Clocks.proposition1_2_i_of_law lam h0 N hN (ChaseEscape.Clocks.mergeFinal_law_of_path_formula lam N (ChaseEscape.Clocks.theorem1_1_proof lam h0 N hN))⟩

/-- Proposition 1.2 (ii) (almost surely): on `E_ext^N`, the last susceptible individual is infected at time
`σ_N(N)` (the process stops then), and `S^(N) = 0`, `I^(N) = N + 2 - ℛ(σ_N(N))`,
`R^(N) = ℛ(σ_N(N))`. -/
theorem proposition1_2_ii (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, S (mergeFinal lam N ω) = 0 →
      stopTime lam N ω = sigma lam N N ω ∧
      I (mergeFinal lam N ω) = N + 2 - rProc (sigma lam N N ω) ω ∧
      R (mergeFinal lam N ω) = rProc (sigma lam N N ω) ω := by
  exact ChaseEscape.Clocks.proposition1_2_ii_proof lam h0 N hN

/-- Proposition 1.2 (iii) (almost surely): off `E_ext^N`, the last infected individual recovers at time
`T = inf {t ≥ 0 : 𝒮̄_N(t) < ℛ(t) - 1}`, and `S^(N) = 𝒮_N(T) = N + 2 - ℛ(T)`, `I^(N) = 0`,
`R^(N) = ℛ(T)`; moreover, if `T > t` then `𝒮_N(ρ(N)) ≤ S^(N) ≤ 𝒮_N(t)`. -/
theorem proposition1_2_iii (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, S (mergeFinal lam N ω) ≠ 0 →
      stopTime lam N ω = sInf {t : ℝ | 0 ≤ t ∧ sbar lam N t ω + 1 < rProc t ω} ∧
      S (mergeFinal lam N ω) = sN lam N (stopTime lam N ω) ω ∧
      S (mergeFinal lam N ω) = N + 2 - rProc (stopTime lam N ω) ω ∧
      I (mergeFinal lam N ω) = 0 ∧
      R (mergeFinal lam N ω) = rProc (stopTime lam N ω) ω ∧
      ∀ t : ℝ, 0 ≤ t → t < stopTime lam N ω →
        sN lam N (rho N ω) ω ≤ S (mergeFinal lam N ω) ∧
          S (mergeFinal lam N ω) ≤ sN lam N t ω := by
  exact ChaseEscape.Clocks.proposition1_2_iii_proof lam h0 N hN

/-- Proposition 1.2 (iv): almost surely, `R^(N) ≤ ℛ(σ_N(N))`. -/
theorem proposition1_2_iv (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, R (mergeFinal lam N ω) ≤ rProc (sigma lam N N ω) ω := by
  exact ChaseEscape.Clocks.proposition1_2_iv_proof lam h0 N hN

/-- Proposition 1.3 (i): the gaps `J_i - J_{i-1}` (`i ≥ 1`) between the birth times of a Yule
process of parameter `λ` are independent, and `J_i - J_{i-1}` has law `Exp(λ i)` (`HasLaw`: it is
almost everywhere measurable and its image measure is `Exp(λ i)`). -/
theorem proposition1_3_i (lam : ℝ) (h0 : 0 < lam) :
    iIndepFun (fun i ω => yuleJump ω (i + 1) - yuleJump ω i) (yuleMeasure lam) ∧
      ∀ i : ℕ, HasLaw (fun ω => yuleJump ω (i + 1) - yuleJump ω i)
        (expMeasure (lam * (i + 1))) (yuleMeasure lam) := by
  exact ChaseEscape.Yule.proposition1_3_i_proof lam h0

/-- Proposition 1.3 (ii): `P(Y_t = k) = e^{-λt} (1 - e^{-λt})^{k-1}` for `t ≥ 0`, `k ≥ 1`. -/
theorem proposition1_3_ii (lam : ℝ) (h0 : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : 1 ≤ k) :
    (yuleMeasure lam).real {ω | yuleProc ω t = k} =
      Real.exp (-lam * t) * (1 - Real.exp (-lam * t)) ^ (k - 1) := by
  exact ChaseEscape.Yule.proposition1_3_ii_proof lam h0 t ht k hk

/-- Proposition 1.3 (iii): `e^{-λt} Y_t` converges almost surely as `t → ∞` to the terminal
value `ℰ`, which has law `Exp(1)` (`HasLaw`, as in (i)). -/
theorem proposition1_3_iii (lam : ℝ) (h0 : 0 < lam) :
    (∀ᵐ ω ∂yuleMeasure lam,
      Tendsto (fun t : ℝ => Real.exp (-lam * t) * yuleProc ω t) atTop
        (𝓝 (yuleTerminal lam ω))) ∧
      HasLaw (yuleTerminal lam) (expMeasure 1) (yuleMeasure lam) := by
  exact ChaseEscape.Yule.proposition1_3_iii_proof lam h0

/-- Proposition 1.4 (Kendall): with `ℰ` the terminal value of the Yule process `Y`, for every
`0 < t_1 < ⋯ < t_k`, integers `n_i ≥ 1` and Borel `B ⊆ ℝ` (the paper takes `B ⊂ [0, ∞]`; `ℰ` is finite almost
surely),
`P(Y_{log(1 + t_i/ℰ)/λ} = n_i for every i, ℰ ∈ B) = P(ℰ ∈ B) P(𝒫_{t_i} = n_i - 1 for every i)`,
where `𝒫` is a Poisson process of intensity `1` started from `0`. -/
theorem proposition1_4 (lam : ℝ) (h0 : 0 < lam) (k : ℕ) (t : Fin k → ℝ) (ht0 : ∀ i, 0 < t i)
    (ht : StrictMono t) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (B : Set ℝ) (hB : MeasurableSet B) :
    (yuleMeasure lam).real {ω | (∀ i, yuleProc ω
        (1 / lam * Real.log (1 + t i / yuleTerminal lam ω)) = n i) ∧ yuleTerminal lam ω ∈ B} =
      (yuleMeasure lam).real {ω | yuleTerminal lam ω ∈ B} *
        poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = n i - 1} := by
  exact ChaseEscape.Yule.proposition1_4_proof lam h0 k t ht0 ht n hn B hB

/-! ## Sections 2 and 3 -/

/-- Lemma 2.1: `P(σ_N(N) < ρ(N) and 𝒮̄_N(t) < ℛ(t) - 1 for some 0 ≤ t ≤ σ_N(N)) → 0`. -/
theorem lemma2_1 (lam : ℝ) (h0 : 0 < lam) :
    Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
      ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0) := by
  exact ChaseEscape.Est.lemma2_1_proof lam h0

/-- Lemma 3.1: there is `C > 0` such that for every `N ≥ 1`,
`P(𝒮̄_N(t) < ℛ(t) - 1 for some t ∈ [ρ(2), min(ρ(N) - 1/ln N, σ_N(N))]) ≤ C / N²`. (At `N = 1`,
the paper leaves `1/ln 1` undefined; Lean's `1 / ln 1 = 0` makes the interval
`[ρ(2), min(ρ(1), σ_1(1))]`, which is empty almost surely, since `ρ(1) < ρ(2)` almost surely.) -/
theorem lemma3_1 (lam : ℝ) (h0 : 0 < lam) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      clockMeasure.real {ω | ∃ t ∈ Set.Icc (rho 2 ω)
          (min (rho N ω - 1 / Real.log N) (sigma lam N N ω)),
        sbar lam N t ω + 1 < rProc t ω} ≤ C / (N : ℝ) ^ 2 := by
  exact ChaseEscape.Est.lemma3_1_proof lam h0

/-! ## Section 4 -/

/-- The law of `τ_N`, the `N`-th jump time of a Poisson process of intensity `1`: the sum of
`N` independent `Exp(1)` variables, that is, `Gamma(N, 1)` (shape `N`, rate `1`). It is used for
`N ≥ 1` only (Mathlib's `gammaMeasure 0 1` is the zero measure, not `δ₀`). -/
noncomputable def tauLaw (N : ℕ) : Measure ℝ := gammaMeasure N 1

/-- Lemma 4.2 (i): for `N ≥ 1`, `P(τ_N / N ≥ x) ≤ exp(-N (x - 1 - ln x))` when `x ≥ 1`, and
`P(τ_N / N ≤ x) ≤ exp(-N (x - 1 - ln x))` when `x ∈ (0, 1)`. -/
theorem lemma4_2_i (N : ℕ) (hN : 1 ≤ N) :
    (∀ x : ℝ, 1 ≤ x → (tauLaw N).real {y | x ≤ y / N} ≤ Real.exp (-N * (x - 1 - Real.log x))) ∧
      ∀ x : ℝ, 0 < x → x < 1 →
        (tauLaw N).real {y | y / N ≤ x} ≤ Real.exp (-N * (x - 1 - Real.log x)) := by
  exact ChaseEscape.Est.lemma4_2_i_proof N hN

/-- Lemma 4.2 (ii): `P(|τ_N - N| > N^{3/4}) = oe(N)`. -/
theorem lemma4_2_ii :
    IsOe fun N => (tauLaw N).real {y | (N : ℝ) ^ (3 / 4 : ℝ) < |y - N|} := by
  exact ChaseEscape.Est.lemma4_2_ii_proof

/-- Lemma 4.2 (iii): for every `η > 0` there is `C > 0` such that
`P(𝒫_{(1 + N^{-η}) i} < i) ≤ exp(-C i N^{-2η})` for every `i, N ≥ 1`, where `𝒫_s` has the
Poisson law of parameter `s`. -/
theorem lemma4_2_iii (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ i N : ℕ, 1 ≤ i → 1 ≤ N →
      (poissonMeasure (Real.toNNReal ((1 + (N : ℝ) ^ (-η)) * i))).real {m | m < i} ≤
        Real.exp (-C * i * (N : ℝ) ^ (-2 * η)) := by
  exact ChaseEscape.Est.lemma4_2_iii_proof η hη

/-- Lemma 4.2 (iv): for every `η ∈ (0, 1)` there is `C > 0` such that
`P(τ_N ≤ N^η ℰ) ≤ exp(-C N^{1-η})` for every `N ≥ 1`, where `ℰ` is an `Exp(1)` variable
independent of `τ_N`. -/
theorem lemma4_2_iv (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      ((tauLaw N).prod (expMeasure 1)).real {z | z.1 ≤ (N : ℝ) ^ η * z.2} ≤
        Real.exp (-C * (N : ℝ) ^ (1 - η)) := by
  exact ChaseEscape.Est.lemma4_2_iv_proof η hη0 hη1

/-- Lemma 4.2 (v): for every `r ≥ 1` there is `c_r > 0` such that
`E[(1 + 𝒫_s)^r] ≤ c_r (1 + s^r)` for every `s ≥ 0`, where `𝒫_s` has the Poisson law of
parameter `s` (the expectation being finite). -/
theorem lemma4_2_v (r : ℝ) (hr : 1 ≤ r) :
    ∃ c > 0, ∀ s : ℝ≥0,
      Integrable (fun m : ℕ => (1 + (m : ℝ)) ^ r) (poissonMeasure s) ∧
        ∫ m, (1 + (m : ℝ)) ^ r ∂poissonMeasure s ≤ c * (1 + (s : ℝ) ^ r) := by
  exact ChaseEscape.Est.lemma4_2_v_proof r hr

/-- The law of the pair `(ℰ, ℰ̄)` of independent `Exp(1)` variables of Lemma 4.3. -/
noncomputable def pairLaw : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

/-- The event `(1 + a/ℰ̄)^{1/λ} < 1 + b/ℰ` of Lemma 4.3, for `z = (ℰ, ℰ̄)`. -/
def eventUV (lam a b : ℝ) : Set (ℝ × ℝ) :=
  {z | (1 + a / z.2) ^ (1 / lam) < 1 + b / z.1}

/-- Lemma 4.3 (i): for `λ ∈ (0, 1)` and positive `a_N ∼ N`, `b_N ∼ N`,
`P((1 + a_N/ℰ̄)^{1/λ} < 1 + b_N/ℰ) ∼ Γ(1 + 1/λ) / N^{1/λ - 1}`. -/
theorem lemma4_3_i (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ) (ha : ∀ N, 0 < a N)
    (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ)) (hbN : b ~[atTop] fun N => (N : ℝ)) :
    (fun N => pairLaw.real (eventUV lam (a N) (b N))) ~[atTop]
      fun N => Real.Gamma (1 + 1 / lam) / (N : ℝ) ^ (1 / lam - 1) := by
  exact ChaseEscape.Est.lemma4_3_i_proof lam h0 h1 a b ha hb haN hbN

/-- Lemma 4.3 (ii): under the same assumptions, conditionally on the event of (i), the variable
`1 + ℰ/b_N - (ℰ/b_N) (1 + a_N/ℰ̄)^{1/λ}` converges in distribution to the uniform law on
`[0, 1]`, and also in `L^1`. -/
theorem lemma4_3_ii (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ) (ha : ∀ N, 0 < a N)
    (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ)) (hbN : b ~[atTop] fun N => (N : ℝ)) :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      (∀ N, (μs N : Measure ℝ) = (pairLaw[|eventUV lam (a N) (b N)]).map
        (fun z => 1 + z.1 / b N - z.1 / b N * (1 + a N / z.2) ^ (1 / lam))) ∧
      (μ : Measure ℝ) = volume.restrict (Set.Icc 0 1) ∧ ConvInLp 1 μs μ := by
  exact ChaseEscape.Est.lemma4_3_ii_proof lam h0 h1 a b ha hb haN hbN

/-- Lemma 4.3 (iii): under the same assumptions,
`P((1 + b_N/ℰ) e^{-1/ln N} ≤ (1 + a_N/ℰ̄)^{1/λ} ≤ 1 + b_N/ℰ) = o(N^{1 - 1/λ})`. -/
theorem lemma4_3_iii (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (a b : ℕ → ℝ)
    (ha : ∀ N, 0 < a N) (hb : ∀ N, 0 < b N) (haN : a ~[atTop] fun N => (N : ℝ))
    (hbN : b ~[atTop] fun N => (N : ℝ)) :
    (fun N => pairLaw.real {z | (1 + b N / z.1) * Real.exp (-1 / Real.log N) ≤
        (1 + a N / z.2) ^ (1 / lam) ∧ (1 + a N / z.2) ^ (1 / lam) ≤ 1 + b N / z.1}) =o[atTop]
      fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  exact ChaseEscape.Est.lemma4_3_iii_proof lam h0 h1 a b ha hb haN hbN

/-- Corollary 4.4: for `λ ∈ (0, 1)`, `P(σ_N(N) < ρ(N)) ∼ Γ(1 + 1/λ) / N^{1/λ - 1}`. -/
theorem corollary4_4 (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω}) ~[atTop]
      fun N => Real.Gamma (1 + 1 / lam) / (N : ℝ) ^ (1 / lam - 1) := by
  exact ChaseEscape.Est.corollary4_4_proof lam h0 h1

/-- Lemma 4.5: for `λ ∈ (0, 1)`, `P(σ_N(N) < ρ(N), σ_N(1) > ρ(1)) = o(N^{1 - 1/λ})`. -/
theorem lemma4_5 (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧ rho 1 ω < sigma lam N 1 ω})
      =o[atTop] fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  exact ChaseEscape.Est.lemma4_5_proof lam h0 h1

end ChaseEscape
