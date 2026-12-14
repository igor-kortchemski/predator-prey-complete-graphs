module

public import ChaseEscape.Yule.Kendall
public import ChaseEscape.Prob.Inversion
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Set.Nat

/-!
# Geometric counts for the Kendall construction

The Kendall population at a finite time is one plus the number of positive-index birth epochs
up to that time. Strict monotonicity identifies a population event with the corresponding epoch
bracket, and the epoch distribution functions telescope to the geometric law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ChaseEscape.Y3

/-- The population in Kendall's logarithmic construction at time `t`. -/
noncomputable def kendallCount (c : ℝ) (ω : ℕ → ℝ) (t : ℝ) : ℕ :=
  1 + {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t}.ncard

private lemma strictMono_H {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) : StrictMono (fun j => H j ω) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [H_succ]
  linarith [hω (j + 1)]

private lemma H_pos' {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) (j : ℕ) : 0 < H j ω := by
  induction j with
  | zero => simpa using hω 0
  | succ j ih => rw [H_succ]; exact add_pos ih (hω (j + 1))

private lemma strictMono_Jyule {c : ℝ} (hc : 0 < c) {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) :
    StrictMono (fun j => Jyule c j ω) := by
  have hH := strictMono_H hω
  apply strictMono_nat_of_lt_succ
  intro j
  unfold Jyule
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hc)
  apply Real.log_lt_log (div_pos (H_pos' hω j) (hω 0))
  exact (div_lt_div_iff_of_pos_right (hω 0)).2 (hH (Nat.lt_succ_self j))

private lemma finite_epochs_of_finite_ncard {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t}.Finite := by
  let q : ℝ := 1 - Real.exp (-(c * t))
  let A : Set (ℕ → ℝ) := ⋂ k : ℕ, {ω | Jyule c k ω ≤ t}
  have hA : P.real A = 0 := by
    have hq0 : 0 ≤ q := by
      dsimp [q]
      rw [sub_nonneg, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hc.le ht)
    have hq1 : q < 1 := by dsimp [q]; linarith [Real.exp_pos (-(c * t))]
    have hpow : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto hpow
    filter_upwards [] with k
    calc
      P.real A ≤ P.real {ω | Jyule c k ω ≤ t} := measureReal_mono (iInter_subset _ k)
      _ = q ^ k := by rw [Jyule_cdf hc k ht]
  have hAzero : P A = 0 := (measureReal_eq_zero_iff (measure_ne_top P A)).mp hA
  filter_upwards [ae_pos, measure_eq_zero_iff_ae_notMem.mp hAzero] with ω hω hAω
  by_contra hfin
  have hk : ∃ k, t < Jyule c k ω := by
    simpa only [A, mem_iInter, not_forall, mem_ofPred_eq, not_le] using hAω
  obtain ⟨k, hk⟩ := hk
  have hsub : {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t} ⊆ Iio k := by
    intro j hj
    by_contra hjk
    exact (not_le_of_gt hk)
      (((strictMono_Jyule hc hω).monotone (Nat.le_of_not_gt hjk)).trans hj.2)
  exact hfin (Set.Finite.subset (finite_Iio k) hsub)

private lemma count_eq_iff {z : ℕ → ℝ} (hz : StrictMono z) {t : ℝ} (hz0 : z 0 ≤ t) {k : ℕ}
    (hfin : {j : ℕ | 1 ≤ j ∧ z j ≤ t}.Finite) :
    1 + {j : ℕ | 1 ≤ j ∧ z j ≤ t}.ncard = k + 1 ↔ z k ≤ t ∧ t < z (k + 1) := by
  constructor
  · intro h
    have hcard : {j : ℕ | 1 ≤ j ∧ z j ≤ t}.ncard = k := by omega
    have hlo : z k ≤ t := by
      rcases k with _ | k
      · exact hz0
      by_contra hk
      have hsub : {j : ℕ | 1 ≤ j ∧ z j ≤ t} ⊆ Ioc 0 k := by
        intro j hj
        refine ⟨hj.1, Nat.le_of_lt_succ ?_⟩
        by_contra hjk
        exact (not_le_of_gt (lt_of_not_ge hk)) ((hz.monotone (Nat.le_of_not_gt hjk)).trans hj.2)
      have := ncard_le_ncard hsub (finite_Ioc 0 k)
      simp [hcard] at this
    have hhi : t < z (k + 1) := by
      by_contra hk
      have hsub : Ioc 0 (k + 1) ⊆ {j : ℕ | 1 ≤ j ∧ z j ≤ t} := by
        intro j hj
        exact ⟨hj.1, (hz.monotone hj.2).trans (le_of_not_gt hk)⟩
      have := ncard_le_ncard hsub hfin
      simp [hcard] at this
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have heq : {j : ℕ | 1 ≤ j ∧ z j ≤ t} = Ioc 0 k := by
      ext j
      constructor
      · intro hj
        refine ⟨hj.1, ?_⟩
        by_contra hjk
        exact (not_le_of_gt hhi) ((hz.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hjk))).trans hj.2)
      · intro hj
        exact ⟨hj.1, (hz.monotone hj.2).trans hlo⟩
    simp [heq, Nat.add_comm]

/-- On positive streams with finite epoch counts, a population value is exactly an epoch bracket. -/
lemma kendallCount_eq_iff {c : ℝ} (hc : 0 < c) {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hfin : {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t}.Finite) :
    kendallCount c ω t = k + 1 ↔ Jyule c k ω ≤ t ∧ t < Jyule c (k + 1) ω :=
  count_eq_iff (strictMono_Jyule hc hω) (by simp [Jyule, ht]) hfin

/-- The Kendall population has the geometric distribution with ratio `exp (-c * t)`. -/
lemma kendallCount_prob {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    P.real {ω | kendallCount c ω t = k + 1} =
      Real.exp (-(c * t)) * (1 - Real.exp (-(c * t))) ^ k := by
  let q : ℝ := 1 - Real.exp (-(c * t))
  have heq : {ω | kendallCount c ω t = k + 1} =ᵐ[P]
      {ω | Jyule c k ω ≤ t} \ {ω | Jyule c (k + 1) ω ≤ t} := by
    filter_upwards [ae_pos, finite_epochs_of_finite_ncard hc ht] with ω hω hfin
    simp only [mem_ofPred_eq, Set.mem_sdiff, not_le]
    apply propext
    exact kendallCount_eq_iff hc hω ht hfin
  rw [measureReal_def, measure_congr heq, ← measureReal_def]
  rw [measureReal_sdiff'
    (measurableSet_le (measurable_Jyule c (k + 1)) measurable_const)]
  have hu : {ω | Jyule c k ω ≤ t} ∪ {ω | Jyule c (k + 1) ω ≤ t} =ᵐ[P]
      {ω | Jyule c k ω ≤ t} := by
    filter_upwards [ae_pos] with ω hω
    simp only [Set.mem_union, mem_ofPred_eq]
    apply propext
    constructor
    · rintro (h | h)
      · exact h
      · exact ((strictMono_Jyule hc hω).monotone (Nat.le_succ k)).trans h
    · exact Or.inl
  rw [measureReal_def, measure_congr hu, ← measureReal_def,
    Jyule_cdf hc k ht, Jyule_cdf hc (k + 1) ht]
  have hexp : 1 - (1 - Real.exp (-(c * t))) = Real.exp (-(c * t)) := by ring
  rw [← hexp, pow_succ]
  ring

end ChaseEscape.Y3
