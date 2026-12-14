module

public import ChaseEscape.Est.YStar
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! A quadratic error bound for the final epoch race and its Gamma asymptotic. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Real

namespace ChaseEscape.Est

private theorem geometric_error (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ (n : ℝ) * q - (1 - (1 - q) ^ n) ∧
    (n : ℝ) * q - (1 - (1 - q) ^ n) ≤ (n : ℝ) * (n - 1) / 2 * q ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hF : 0 ≤ 1 - (1 - q) ^ n :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    have hF' : 1 - (1 - q) ^ n ≤ (n : ℝ) * q := by linarith [ih.1]
    have he : ((n + 1 : ℕ) : ℝ) * q - (1 - (1 - q) ^ (n + 1)) =
        ((n : ℝ) * q - (1 - (1 - q) ^ n)) + q * (1 - (1 - q) ^ n) := by
      push_cast
      rw [pow_succ]
      ring
    rw [he]
    constructor
    · exact add_nonneg ih.1 (mul_nonneg hq hF)
    · calc
        _ ≤ (n : ℝ) * (n - 1) / 2 * q ^ 2 + q * ((n : ℝ) * q) :=
          add_le_add ih.2 (mul_le_mul_of_nonneg_left hF' hq)
        _ = _ := by push_cast; ring

/-- The expected first-order approximation to the race has a quadratic error. -/
theorem Cor44.race_error (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    let q := fun ω => exp (-sigma lam N N ω)
    let d := (N : ℝ) * (∫ ω, q ω ∂clockMeasure) -
      clockMeasure.real {ω | sigma lam N N ω < rho N ω}
    0 ≤ d ∧ d ≤ (N : ℝ) * (N - 1) / 2 * (∫ ω, q ω ^ 2 ∂clockMeasure) := by
  dsimp only
  let q := fun ω => exp (-sigma lam N N ω)
  let F := fun ω => 1 - (1 - q ω) ^ N
  have hm : Measurable q := (K1.measurable_sigma lam N N).neg.exp
  have hb : ∀ᵐ ω ∂clockMeasure, q ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [K1.ae_positive] with ω hω
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun i _ => div_nonneg (hω.1 i).le (by positivity)))⟩
  have hi {f : ClockSpace → ℝ} (hf : Measurable f)
      (hf' : ∀ᵐ ω ∂clockMeasure, f ω ∈ Set.Icc (0 : ℝ) 1) : Integrable f clockMeasure :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable <| hf'.mono fun ω hω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hω.1] using hω.2
  have hq := hi hm hb
  have hq2 := hi (hm.pow_const 2) (hb.mono fun ω hω =>
    ⟨sq_nonneg _, pow_le_one₀ hω.1 hω.2⟩)
  have hF : Integrable F clockMeasure := by
    apply hi (measurable_const.sub ((measurable_const.sub hm).pow_const N))
    filter_upwards [hb] with ω hω
    change F ω ∈ Set.Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith [hω.2]) (by linarith [hω.1])),
      sub_le_self _ (pow_nonneg (by linarith [hω.2]) _)⟩
  rw [YStar.measureReal_sigma_lt_rho lam hlam]
  change 0 ≤ (N : ℝ) * (∫ ω, q ω ∂clockMeasure) - (∫ ω, F ω ∂clockMeasure) ∧ _
  rw [← integral_const_mul, ← integral_sub (hq.const_mul _) hF, ← integral_const_mul]
  constructor
  · exact integral_nonneg_of_ae (hb.mono fun ω hω => (geometric_error N hω.1 hω.2).1)
  · exact integral_mono_ae ((hq.const_mul _).sub hF) (hq2.const_mul _)
      (hb.mono fun ω hω => (geometric_error N hω.1 hω.2).2)

/-- The linear upper bound from the first moment of the final death epoch. -/
theorem Cor44.measureReal_race_le (lam : ℝ) (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    clockMeasure.real {ω | sigma lam N N ω < rho N ω} ≤
      (N : ℝ) * Gamma (1 + 1 / lam) * (N : ℝ) ^ (-(1 / lam)) := by
  have h := (Cor44.race_error lam hlam N).1
  have hm : (∫ ω, exp (-sigma lam N N ω) ∂clockMeasure) =
      mgf (sigma lam N N) clockMeasure (-1) := by simp [mgf]
  rw [hm, E3.mgf_sigma_endpoint_neg lam hlam N zero_le_one] at h
  exact (sub_nonneg.mp h).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (E3.mgf_rho_neg_le (by positivity) hN) (by positivity))

/-- Corollary 4.4. -/
theorem corollary4_4_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω}) ~[atTop]
      fun N => Gamma (1 + 1 / lam) / (N : ℝ) ^ (1 / lam - 1) := by
  let a : ℝ := 1 / lam
  have ha : 1 < a := (lt_div_iff₀ h0).mpr (by simpa using h1)
  let p := fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω}
  let m := fun (v : ℝ) (N : ℕ) => ∫ ω, exp (-sigma lam N N ω) ^ v ∂clockMeasure
  let G := Gamma (1 + a)
  have hG : 0 < G := Gamma_pos_of_pos (by linarith)
  have hlead : Tendsto (fun N : ℕ => (N : ℝ) ^ a * m 1 N) atTop (𝓝 G) :=
    E3.tendsto_rpow_mul_integral_endpoint_rpow lam h0 zero_le_one
  have hsecond : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 * a) * m 2 N) atTop
      (𝓝 (Gamma (1 + 2 * a))) := by
    simpa only [a, mul_one_div] using
      E3.tendsto_rpow_mul_integral_endpoint_rpow lam h0 (show (0 : ℝ) ≤ 2 by norm_num)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - a)) atTop (𝓝 0) := by
    rw [show 1 - a = -(a - 1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (a - 1) * ((N : ℝ) * m 1 N - p N)) atTop (𝓝 0) := by
    have hu := hpow.mul hsecond
    rw [zero_mul] at hu
    apply squeeze_zero' ?_ ?_ hu
    · exact Eventually.of_forall fun N => mul_nonneg (rpow_nonneg (by positivity) _)
        (by simpa only [m, rpow_one, p] using (Cor44.race_error lam h0 N).1)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hn : 0 < (N : ℝ) := by exact_mod_cast hN
      have h : (N : ℝ) * m 1 N - p N ≤ (N : ℝ) * (N - 1) / 2 * m 2 N := by
        simpa only [m, p, rpow_one, rpow_two] using (Cor44.race_error lam h0 N).2
      have hm : 0 ≤ m 2 N := integral_nonneg fun _ => rpow_nonneg (exp_pos _).le _
      calc
        _ ≤ (N : ℝ) ^ (a - 1) * ((N : ℝ) * (N - 1) / 2 * m 2 N) :=
          mul_le_mul_of_nonneg_left h (rpow_nonneg hn.le _)
        _ ≤ (N : ℝ) ^ (a - 1) * ((N : ℝ) ^ 2 * m 2 N) := by
          gcongr
          nlinarith
        _ = (N : ℝ) ^ (1 - a) * ((N : ℝ) ^ (2 * a) * m 2 N) := by
          rw [← rpow_two, ← mul_assoc, ← rpow_add hn, ← mul_assoc, ← rpow_add hn]
          rw [show a - 1 + 2 = 1 - a + 2 * a by ring]
  have hp : Tendsto (fun N : ℕ => (N : ℝ) ^ (a - 1) * p N) atTop (𝓝 G) := by
    have ht := hlead.sub herr
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    have he : (N : ℝ) ^ (a - 1) * (N : ℝ) = (N : ℝ) ^ a := by
      rw [← rpow_add_one hn.ne']
      congr 1
      ring
    rw [mul_sub, ← mul_assoc, he]
    ring
  change p ~[atTop] (fun N => G / (N : ℝ) ^ (a - 1))
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := hp.div_const G
    rw [div_self hG.ne'] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : 0 < (N : ℝ) := by exact_mod_cast hN
    change (N : ℝ) ^ (a - 1) * p N / G = p N / (G / (N : ℝ) ^ (a - 1))
    rw [div_div_eq_mul_div, mul_comm]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (div_pos hG (rpow_pos_of_pos (by exact_mod_cast hN) _)).ne'

end ChaseEscape.Est
