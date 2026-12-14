module

public import ChaseEscape.Clocks.Race
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The narrow-band estimate for the last death epoch and the last birth epoch. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ChaseEscape.Band

open ChaseEscape K1 K3

private lemma scalar_derivative_bound (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (N : ℝ) * q ^ (N - 1) * (1 - q) ≤ 1 := by
  have hsum : (N : ℝ) * q ^ (N - 1) ≤ ∑ i ∈ Finset.range N, q ^ i := by
    calc
      (N : ℝ) * q ^ (N - 1) = ∑ _i ∈ Finset.range N, q ^ (N - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range N, q ^ i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  have hm := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hq1)
  rw [geom_sum_mul_neg] at hm
  linarith [pow_nonneg hq0 N]

private noncomputable def epochCDF (N : ℕ) (t : ℝ) : ℝ := (1 - Real.exp (-t)) ^ N

private lemma hasDerivAt_epochCDF (N : ℕ) (x : ℝ) :
    HasDerivAt (epochCDF N)
      ((N : ℝ) * (1 - Real.exp (-x)) ^ (N - 1) * Real.exp (-x)) x := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg x).exp
  have hb : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-x)) x := by
    simpa only [neg_neg] using he.const_sub 1
  exact hb.pow N

private lemma epochCDF_sub_le (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    epochCDF N b - epochCDF N a ≤ b - a := by
  have h := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    (f := epochCDF N) (by unfold epochCDF; fun_prop) (by unfold epochCDF; fun_prop) (C := 1)
    (fun x hx => by
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_epochCDF N x).deriv]
      have he0 := Real.exp_pos (-x)
      have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
      have hq0 : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr he1
      have hq1 : 1 - Real.exp (-x) ≤ 1 := by linarith
      simpa only [sub_sub_cancel] using scalar_derivative_bound N hq0 hq1)
    a ha b (ha.trans hab) hab
  simpa using h

private lemma map_rho_real_Ioc (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (clockMeasure.map (rho N)).real (Ioc a b) = epochCDF N b - epochCDF N a := by
  have hset : Ioc a b = Iic b \ Iic a := by
    ext x
    simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]
    constructor
    · rintro ⟨hax, hxb⟩
      exact ⟨hxb, hax⟩
    · rintro ⟨hxb, hax⟩
      exact ⟨hax, hxb⟩
  rw [hset, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic,
    map_measureReal_apply (measurable_rho N) measurableSet_Iic,
    map_measureReal_apply (measurable_rho N) measurableSet_Iic]
  change clockMeasure.real {ω | rho N ω ≤ b} - clockMeasure.real {ω | rho N ω ≤ a} = _
  rw [rho_cdf N (ha.trans hab), rho_cdf N ha]
  rfl

private lemma map_rho_real_Ioc_le (N : ℕ) {a : ℝ} (ha : 0 ≤ a) {h : ℝ} (hh : 0 ≤ h) :
    (clockMeasure.map (rho N)).real (Ioc a (a + h)) ≤ h := by
  rw [map_rho_real_Ioc N ha (by linarith)]
  simpa using epochCDF_sub_le N ha (show a ≤ a + h by linarith)

private def bandSet (h : ℝ) : Set (ℝ × ℝ) := {z | 0 < z.2 - z.1 ∧ z.2 - z.1 ≤ h}

private lemma measurable_bandSet (h : ℝ) : MeasurableSet (bandSet h) := by
  exact (measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)).inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)

private lemma band_section (h : ℝ) (s : ℝ) :
    Prod.mk s ⁻¹' bandSet h = Ioc s (s + h) := by
  ext r
  change (0 < r - s ∧ r - s ≤ h) ↔ (s < r ∧ r ≤ s + h)
  constructor
  · rintro ⟨hsr, hr⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hsr, hr⟩
    exact ⟨by linarith, by linarith⟩

private lemma sigma_nonneg_of_good {lam : ℝ} (hlam : 0 < lam) (N : ℕ)
    {ω : ClockSpace} (hω : Good lam N ω) : 0 ≤ sigma lam N N ω := by
  unfold sigma
  exact Finset.sum_nonneg fun m _hm =>
    div_nonneg (hω.death_pos m).le (by positivity)

private lemma ae_map_sigma_nonneg {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∀ᵐ s ∂clockMeasure.map (sigma lam N N), 0 ≤ s := by
  rw [ae_map_iff (measurable_sigma lam N N).aemeasurable measurableSet_Ici]
  filter_upwards [ae_good lam N] with ω hω
  exact sigma_nonneg_of_good hlam N hω

private lemma indep_sigma_rho (lam : ℝ) (N : ℕ) :
    IndepFun (sigma lam N N) (rho N) clockMeasure := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  exact indepFun_prod (μ := μ) (ν := μ)
    (X := fun x => sigma lam N N (x, 0)) (Y := fun y => rho N (0, y))
    ((measurable_sigma lam N N).comp (by fun_prop))
    ((measurable_rho N).comp (by fun_prop))

/-- The probability that the last birth follows the last death by a positive amount at most `h`
is at most `h`. -/
theorem band_estimate (lam : ℝ) (hlam : 0 < lam) (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    clockMeasure.real {ω | 0 < rho N ω - sigma lam N N ω ∧
      rho N ω - sigma lam N N ω ≤ h} ≤ h := by
  let μS := clockMeasure.map (sigma lam N N)
  let μR := clockMeasure.map (rho N)
  let pair := fun ω : ClockSpace => (sigma lam N N ω, rho N ω)
  have hpair : Measurable pair := (measurable_sigma lam N N).prodMk (measurable_rho N)
  have hmap : clockMeasure.map pair = μS.prod μR :=
    (indep_sigma_rho lam N).map_prod_eq_prod_map_map
      (measurable_sigma lam N N).aemeasurable (measurable_rho N).aemeasurable
  change clockMeasure.real {ω | 0 < rho N ω - sigma lam N N ω ∧
    rho N ω - sigma lam N N ω ≤ h} ≤ h
  rw [show {ω | 0 < rho N ω - sigma lam N N ω ∧ rho N ω - sigma lam N N ω ≤ h} =
    pair ⁻¹' bandSet h from rfl,
    ← map_measureReal_apply hpair (measurable_bandSet h), hmap,
    measureReal_def, Measure.prod_apply (measurable_bandSet h)]
  simp_rw [band_section]
  have hb : ∫⁻ s, μR (Ioc s (s + h)) ∂μS ≤ ∫⁻ _s, ENNReal.ofReal h ∂μS := by
    apply lintegral_mono_ae
    filter_upwards [ae_map_sigma_nonneg hlam N] with s hs
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (map_rho_real_Ioc_le N hs hh)
  rw [lintegral_const, measure_univ, mul_one] at hb
  simpa only [ENNReal.toReal_ofReal hh] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

end ChaseEscape.Band
