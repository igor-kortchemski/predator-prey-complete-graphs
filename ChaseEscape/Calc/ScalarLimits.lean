module

public import ChaseEscape.Clocks.Streams
public import ChaseEscape.Calc.Exp
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Exponential moments of birth epochs -/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators

namespace ChaseEscape.E3

/-- The moment-generating function of a finite sum of scaled clocks from one stream. -/
theorem mgf_clock_sum (a : Fin 2) (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ)
    (ht : ∀ i ∈ s, t * c i < 1) :
    mgf (fun ω => ∑ i ∈ s, c i * K1.coordinate (a, i) ω) clockMeasure t =
      ∏ i ∈ s, 1 / (1 - t * c i) := by
  let X (i : ℕ) (ω : ClockSpace) := c i * K1.coordinate (a, i) ω
  have hi : iIndepFun X clockMeasure :=
    (K1.iIndepFun_coordinate.precomp (g := fun i : ℕ => (a, i))
      (fun _ _ h => congrArg Prod.snd h)).comp
      (fun i x => c i * x) (fun _ => by fun_prop)
  change mgf (fun ω => ∑ i ∈ s, X i ω) clockMeasure t = _
  simp only [← Finset.sum_apply]
  rw [hi.mgf_sum (fun i => (K1.measurable_coordinate (a, i)).const_mul _) s]
  apply Finset.prod_congr rfl
  intro i his
  change (∫ ω, exp (t * (c i * K1.coordinate (a, i) ω)) ∂clockMeasure) = _
  simp_rw [← mul_assoc]
  exact Exp.hasLaw_integral_exp one_pos (ht i his) (K1.hasLaw_coordinate (a, i))

/-- The finite product for the Laplace transform of a birth epoch. -/
theorem mgf_rho_neg (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    mgf (rho k) clockMeasure (-v) =
      ∏ i ∈ Finset.range k, ((i : ℝ) + 1) / ((i : ℝ) + 1 + v) := by
  have hp (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity
  have he : rho k = fun ω =>
      ∑ i ∈ Finset.range k, (1 / ((i : ℝ) + 1)) * K1.coordinate (1, i) ω := by
    funext ω
    simp [rho, K1.coordinate, div_eq_mul_inv, mul_comm]
  rw [he, mgf_clock_sum]
  · apply Finset.prod_congr rfl
    intro i _
    have hden : 0 < (i : ℝ) + 1 + v := add_pos_of_pos_of_nonneg (hp i) hv
    have hden' : 0 < 1 - -v * (1 / ((i : ℝ) + 1)) := by
      have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv)
        (div_nonneg zero_le_one (hp i).le)
      linarith
    field_simp [hden.ne', hden'.ne', (hp i).ne']
    ring
  · intro i _
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv)
      (div_nonneg zero_le_one (hp i).le)).trans_lt zero_lt_one

private noncomputable def scaledProduct (v : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ v * ∏ i ∈ Finset.range k, ((i : ℝ) + 1) / ((i : ℝ) + 1 + v)

private theorem scaledProduct_limit {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (scaledProduct v) atTop (𝓝 (Gamma (1 + v))) := by
  have hratio : Tendsto (fun k : ℕ => 1 + (1 + v) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 + v))
  simp only [add_zero] at hratio
  have hlim := (GammaSeq_tendsto_Gamma (1 + v)).mul hratio
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hfac (n : ℕ) : (↑(Nat.factorial n) : ℝ) =
      ∏ i ∈ Finset.range n, ((i : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ, mul_comm]
      norm_cast
  have hp (i : ℕ) : 0 < 1 + v + (i : ℝ) := by positivity
  have hprod : 0 < ∏ i ∈ Finset.range k, (1 + v + (i : ℝ)) :=
    Finset.prod_pos fun i _ => hp i
  have hden (i : ℕ) : (i : ℝ) + 1 + v = 1 + v + (i : ℝ) := by ring
  unfold GammaSeq scaledProduct
  rw [Finset.prod_range_succ, hfac, rpow_add hk', rpow_one]
  simp_rw [hden]
  rw [Finset.prod_div_distrib]
  field_simp [hk'.ne', hprod.ne', (hp k).ne']
  ring

private theorem scaledProduct_step {v : ℝ} (hv : 0 ≤ v) {k : ℕ} (hk : 0 < k) :
    scaledProduct v k ≤ scaledProduct v (k + 1) := by
  have hx : 0 < (k : ℝ) := by exact_mod_cast hk
  let x : ℝ := k
  change 0 < x at hx
  have hy : 0 < x + 1 := by positivity
  have ha : 0 < x / (x + 1) := div_pos hx hy
  have hl := log_le_sub_one_of_pos ha
  rw [log_div hx.ne' hy.ne'] at hl
  have hd : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  rw [hd] at hl
  have hm : v * log x + v / (x + 1) ≤ v * log (x + 1) := by
    have h := mul_le_mul_of_nonneg_left hl hv
    rw [mul_sub, mul_neg, ← div_eq_mul_one_div] at h
    linarith
  have hlog := exp_le_exp.mpr hm
  rw [exp_add, mul_comm v (log x), mul_comm v (log (x + 1)),
    ← rpow_def_of_pos hx, ← rpow_def_of_pos hy] at hlog
  have hpow : x ^ v * (1 + v / (x + 1)) ≤ (x + 1) ^ v := by
    exact (mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp (v / (x + 1)))
      (rpow_nonneg hx.le _)).trans hlog
  have hden : 0 < x + 1 + v := add_pos_of_pos_of_nonneg hy hv
  have hh : x ^ v ≤ (x + 1) ^ v * ((x + 1) / (x + 1 + v)) := by
    calc
      x ^ v = (x ^ v * (1 + v / (x + 1))) * ((x + 1) / (x + 1 + v)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (div_nonneg hy.le hden.le)
  unfold scaledProduct
  rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← mul_assoc, mul_right_comm ((↑k + 1 : ℝ) ^ v)]
  exact mul_le_mul_of_nonneg_right hh
    (Finset.prod_nonneg fun i _ => div_nonneg (by positivity) (by positivity))

/-- The rescaled Laplace transforms of the birth epochs converge to a Gamma moment. -/
theorem tendsto_rpow_mul_mgf_rho_neg {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ v * mgf (rho k) clockMeasure (-v))
      atTop (𝓝 (Gamma (1 + v))) := by
  simp_rw [mgf_rho_neg _ hv]
  change Tendsto (scaledProduct v) atTop _
  exact scaledProduct_limit hv

/-- A Gamma moment bounds the Laplace transform at every positive birth index. -/
theorem mgf_rho_neg_le {v : ℝ} (hv : 0 ≤ v) {k : ℕ} (hk : 1 ≤ k) :
    mgf (rho k) clockMeasure (-v) ≤ Gamma (1 + v) * (k : ℝ) ^ (-v) := by
  have hlim : scaledProduct v k ≤ Gamma (1 + v) := by
    refine ge_of_tendsto (scaledProduct_limit hv) ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (scaledProduct_step hv (by omega))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [rpow_neg hk'.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hk' v), mul_comm,
    mgf_rho_neg _ hv]
  exact hlim

/-- The Laplace transform of the last death epoch is the birth transform at the
rate-adjusted argument. -/
theorem mgf_sigma_endpoint_neg (lam : ℝ) (hlam : 0 < lam) (N : ℕ) {v : ℝ}
    (hv : 0 ≤ v) :
    mgf (sigma lam N N) clockMeasure (-v) = mgf (rho N) clockMeasure (-(v / lam)) := by
  have heσ : sigma lam N N = fun ω =>
      ∑ i ∈ Finset.range N, (1 / (lam * ((i : ℝ) + 1))) * K1.coordinate (0, i) ω := by
    funext ω
    simp [sigma, Nat.Ico_zero_eq_range, K1.coordinate, div_eq_mul_inv, mul_comm, mul_left_comm]
  have heρ : rho N = fun ω =>
      ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1)) * K1.coordinate (1, i) ω := by
    funext ω
    simp [rho, K1.coordinate, div_eq_mul_inv, mul_comm]
  have ht (i : ℕ) : -v * (1 / (lam * ((i : ℝ) + 1))) < 1 :=
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) (by positivity)).trans_lt zero_lt_one
  have ht' (i : ℕ) : -(v / lam) * (1 / ((i : ℝ) + 1)) < 1 :=
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hv hlam.le))
      (by positivity)).trans_lt zero_lt_one
  rw [heσ, heρ, mgf_clock_sum _ _ _ _ (fun i _ => ht i),
    mgf_clock_sum _ _ _ _ (fun i _ => ht' i)]
  apply Finset.prod_congr rfl
  intro i _
  rw [show -v * (1 / (lam * ((i : ℝ) + 1))) = -(v / lam) * (1 / ((i : ℝ) + 1))
    by simp only [div_eq_mul_inv, mul_inv, neg_mul, mul_assoc, one_mul]]

private theorem integral_endpoint_rpow_eq_mgf (lam : ℝ) (N : ℕ) (v : ℝ) :
    (∫ ω, exp (-sigma lam N N ω) ^ v ∂clockMeasure) =
      mgf (sigma lam N N) clockMeasure (-v) := by
  unfold mgf
  congr 1
  funext ω
  rw [← exp_mul]
  congr 1
  ring

/-- The finite moment formula for the exponential of the last death epoch. -/
theorem integral_endpoint_rpow (lam : ℝ) (hlam : 0 < lam) (N : ℕ) {v : ℝ}
    (hv : 0 ≤ v) :
    (∫ ω, exp (-sigma lam N N ω) ^ v ∂clockMeasure) =
      ∏ i ∈ Finset.range N, ((i : ℝ) + 1) / ((i : ℝ) + 1 + v / lam) := by
  rw [integral_endpoint_rpow_eq_mgf, mgf_sigma_endpoint_neg lam hlam N hv,
    mgf_rho_neg _ (div_nonneg hv hlam.le)]

/-- The rescaled moments of the exponential of the last death epoch converge to Gamma. -/
theorem tendsto_rpow_mul_integral_endpoint_rpow (lam : ℝ) (hlam : 0 < lam) {v : ℝ}
    (hv : 0 ≤ v) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (v / lam) *
        (∫ ω, exp (-sigma lam N N ω) ^ v ∂clockMeasure))
      atTop (𝓝 (Gamma (1 + v / lam))) := by
  simp_rw [integral_endpoint_rpow_eq_mgf, mgf_sigma_endpoint_neg lam hlam _ hv]
  exact tendsto_rpow_mul_mgf_rho_neg (div_nonneg hv hlam.le)

end ChaseEscape.E3
