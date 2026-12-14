module

public import ChaseEscape.Yule.EpochCDF
public import Mathlib.Probability.StrongLaw

/-!
# Almost-sure inversion of the Kendall construction

The strong law for the exponential coordinates gives `H j / j → 1`. Deterministic count inversion
then identifies the almost-sure martingale limit of the Kendall population with the initial
exponential coordinate.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ChaseEscape.Y3

private instance expOneProbabilityY5 : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-- Every coordinate of the Kendall stream has unit exponential law. -/
lemma hasLaw_kendallCoordinate (i : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω i) (expMeasure 1) P := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).map_eq

/-- The coordinates of the Kendall stream are independent. -/
lemma iIndepFun_kendallCoordinate : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) P :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

private lemma measurable_expDensity : Measurable (exponentialPDF 1) := by
  exact ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)

private lemma expDensity_mul_id (x : ℝ) :
    (exponentialPDF 1 x).toReal • x = (Ioi 0).indicator (fun x : ℝ => Real.exp (-x) * x) x := by
  by_cases hx : 0 < x
  · rw [exponentialPDF_eq]
    simp only [hx.le, ite_true, one_mul]
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg (-x))]
    simp [hx, smul_eq_mul]
  · have hx' : x ≤ 0 := le_of_not_gt hx
    rcases hx'.lt_or_eq with hxneg | rfl
    · simp [exponentialPDF_eq, hx, not_le_of_gt hxneg, smul_eq_mul]
    · simp [exponentialPDF_eq, smul_eq_mul]

private lemma integrable_id_expMeasure : Integrable id (expMeasure 1) := by
  rw [expMeasure, gammaMeasure]
  change Integrable id (volume.withDensity (exponentialPDF 1))
  rw [integrable_withDensity_iff_integrable_smul' measurable_expDensity
      (by simp only [exponentialPDF]; exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hg : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      Real.GammaIntegral_convergent (s := 2) (by norm_num)
  convert hg.integrable_indicator measurableSet_Ioi using 1
  ext x
  exact expDensity_mul_id x

private lemma integral_id_expMeasure : ∫ x, x ∂expMeasure 1 = 1 := by
  rw [expMeasure, gammaMeasure]
  change (∫ x, x ∂volume.withDensity (exponentialPDF 1)) = 1
  rw [integral_withDensity_eq_integral_toReal_smul measurable_expDensity
      (by simp only [exponentialPDF]; exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫ x, (exponentialPDF 1 x).toReal • x) =
        ∫ x in Ioi 0, Real.exp (-x) * x := by
      simp_rw [expDensity_mul_id]
      rw [integral_indicator measurableSet_Ioi]
    _ = 1 := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)

/-- The initial accumulated time is the initial unit exponential coordinate. -/
lemma hasLaw_H_zero : HasLaw (H 0) (expMeasure 1) P := by
  rw [show H 0 = (fun ω : ℕ → ℝ => ω 0) from funext H_zero]
  exact hasLaw_kendallCoordinate 0

/-- Almost surely, the accumulated Poisson time is asymptotic to its index. -/
lemma ae_H_div : ∀ᵐ ω ∂P, Tendsto (fun j => H j ω / (j : ℝ)) atTop (𝓝 1) := by
  have hmean : ∫ ω, ω 0 ∂P = 1 := by
    rw [(hasLaw_kendallCoordinate 0).integral_eq, integral_id_expMeasure]
  have hraw := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → ℝ) => ω i)
    ((hasLaw_kendallCoordinate 0).integrable integrable_id_expMeasure)
    (fun _ _ hij => iIndepFun_kendallCoordinate.indepFun hij)
    (fun i => (hasLaw_kendallCoordinate i).identDistrib (hasLaw_kendallCoordinate 0))
  rw [hmean] at hraw
  filter_upwards [hraw] with ω hω
  have hshift := hω.comp (tendsto_add_atTop_nat 1)
  have hfactor : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / (j : ℝ)) atTop (𝓝 1) := by
    have hi := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
    simpa only [inv_div, Nat.cast_add, Nat.cast_one, inv_one] using hi
  have hmul := hshift.mul hfactor
  simp only [mul_one] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [Function.comp_apply, H]
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hj)
  have hj10 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma strictMono_H' {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) : StrictMono (fun j => H j ω) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [H_succ]
  linarith [hω (j + 1)]

private lemma strictMono_Jyule' {c : ℝ} (hc : 0 < c) {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) :
    StrictMono (fun j => Jyule c j ω) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hH : 0 < H j ω := by
    induction j with
    | zero => simpa using hω 0
    | succ j ih => rw [H_succ]; exact add_pos ih (hω (j + 1))
  unfold Jyule
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hc)
  apply Real.log_lt_log (div_pos hH (hω 0))
  exact (div_lt_div_iff_of_pos_right (hω 0)).2 (strictMono_H' hω (Nat.lt_succ_self j))

private lemma tendsto_H_atTop {ω : ℕ → ℝ}
    (h : Tendsto (fun j => H j ω / (j : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun j => H j ω) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_ge_atTop 1] with j hj hj1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : j ≠ 0))
  rw [lt_div_iff₀ hj0] at hj
  linarith

/-- Almost surely, every logarithmic birth epoch tends to infinity. -/
lemma ae_Jyule_tendsto {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, Tendsto (fun j => Jyule c j ω) atTop atTop := by
  filter_upwards [ae_pos, ae_H_div] with ω hω hH
  have hHtop := tendsto_H_atTop hH
  have hratio : Tendsto (fun j => H j ω / ω 0) atTop atTop :=
    hHtop.atTop_div_const (hω 0)
  exact (Real.tendsto_log_atTop.comp hratio).const_mul_atTop (inv_pos.mpr hc)

/-- Almost surely, only finitely many Kendall birth epochs lie below any fixed real time. -/
lemma ae_finite_kendall_epochs {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∀ᵐ ω ∂P, {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t}.Finite := by
  filter_upwards [ae_pos, ae_Jyule_tendsto hc] with ω hω hJ
  obtain ⟨k, hk⟩ := (hJ.eventually (eventually_gt_atTop t)).exists
  apply Set.Finite.subset (finite_Iio k)
  intro j hj
  by_contra hjk
  exact (not_le_of_gt hk)
    (((strictMono_Jyule' hc hω).monotone (Nat.le_of_not_gt hjk)).trans hj.2)

/-- Almost surely, the sub-threshold epoch sets are finite at every real time. -/
lemma ae_finite_kendall_epochs_all {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t}.Finite := by
  filter_upwards [ae_pos, ae_Jyule_tendsto hc] with ω hω hJ t
  obtain ⟨k, hk⟩ := (hJ.eventually (eventually_gt_atTop t)).exists
  apply Set.Finite.subset (finite_Iio k)
  intro j hj
  by_contra hjk
  exact (not_le_of_gt hk)
    (((strictMono_Jyule' hc hω).monotone (Nat.le_of_not_gt hjk)).trans hj.2)

private lemma Jyule_le_iff {c : ℝ} (hc : 0 < c) {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i)
    (j : ℕ) (t : ℝ) : Jyule c j ω ≤ t ↔ H j ω ≤ ω 0 * Real.exp (c * t) := by
  have hH : 0 < H j ω := by
    induction j with
    | zero => simpa using hω 0
    | succ j ih => rw [H_succ]; exact add_pos ih (hω (j + 1))
  unfold Jyule
  rw [inv_mul_le_iff₀ hc, Real.log_le_iff_le_exp (div_pos hH (hω 0)),
    div_le_iff₀ (hω 0)]
  constructor <;> intro h <;> nlinarith [mul_comm (ω 0) (Real.exp (c * t))]

private lemma kendallCount_eq_H_ncard {c : ℝ} (hc : 0 < c) {ω : ℕ → ℝ}
    (hω : ∀ i, 0 < ω i) {t : ℝ} (ht : 0 ≤ t)
    (hfin : {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t}.Finite) :
    kendallCount c ω t = {j : ℕ | H j ω ≤ ω 0 * Real.exp (c * t)}.ncard := by
  have hset : {j : ℕ | 1 ≤ j ∧ Jyule c j ω ≤ t} =
      {j : ℕ | 1 ≤ j ∧ H j ω ≤ ω 0 * Real.exp (c * t)} := by
    ext j
    simp only [mem_ofPred_eq]
    exact and_congr_right (fun _ => Jyule_le_iff hc hω j t)
  have hzero : H 0 ω ≤ ω 0 * Real.exp (c * t) := by
    simpa only [H_zero, mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hc.le ht)) (hω 0).le
  have hall : {j : ℕ | H j ω ≤ ω 0 * Real.exp (c * t)} =
      insert 0 {j : ℕ | 1 ≤ j ∧ H j ω ≤ ω 0 * Real.exp (c * t)} := by
    ext j
    by_cases hj : j = 0
    · subst j
      simpa only [H_zero, mem_ofPred_eq, mem_insert_iff, true_or, iff_true] using hzero
    · simp [hj, Nat.one_le_iff_ne_zero.mpr hj]
  unfold kendallCount
  rw [hset, hall, Set.ncard_insert_of_notMem (by simp) (hset ▸ hfin)]
  omega

/-- Almost surely, exponential time reversal of the Kendall population converges to the initial
unit exponential coordinate. -/
lemma ae_tendsto_kendallCount {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ => Real.exp (-c * t) * kendallCount c ω t) atTop (𝓝 (ω 0)) := by
  filter_upwards [ae_pos, ae_H_div, ae_finite_kendall_epochs_all hc] with ω hω hH hfin
  have hmono := strictMono_H' hω
  have hy : Tendsto (fun t : ℝ => ω 0 * Real.exp (c * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop (hω 0)
  have hinv := ChaseEscape.Inversion.tendsto_ncard_le_div hmono hH hy
  have hlim := hinv.const_mul (ω 0)
  simp only [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [kendallCount_eq_H_ncard hc hω ht (hfin t)]
  rw [neg_mul, Real.exp_neg]
  field_simp [ne_of_gt (hω 0), Real.exp_ne_zero]

end ChaseEscape.Y3
