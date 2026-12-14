module

public import ChaseEscape.Defs
import ChaseEscape.Chain.Observables
import ChaseEscape.Thm.T3
import ChaseEscape.Thm.T5Aux
import ChaseEscape.Thm.T7a
import ChaseEscape.Calc.GammaMoments
import ChaseEscape.Prob.LawLpNeg

/-! Theorem 6 (i): the mean and first absolute moment of the subcritical recovered deficit. -/

public section

open Filter Topology MeasureTheory Asymptotics
open scoped ENNReal

namespace ChaseEscape.Thm

private theorem golden_bounds : 0 < goldenThreshold ∧ goldenThreshold < 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  constructor <;> unfold goldenThreshold <;> nlinarith

private theorem exponent_gap {lam : ℝ} (h0 : 0 < lam) :
    (2 - 1 / lam) - (1 - lam) =
      (lam - goldenThreshold) * (lam + goldenThreshold + 1) / lam := by
  have hs := Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)
  have hg : goldenThreshold ^ 2 + goldenThreshold = 1 := by
    unfold goldenThreshold
    nlinarith
  field_simp [h0.ne']
  nlinarith

private theorem deficit_mean (lam : ℝ) (N : ℕ) :
    (N : ℝ) - expect lam N (fun x => (R x : ℝ)) =
      expect lam N (fun x => (S x : ℝ)) + expect lam N (fun x => (I x : ℝ)) - 2 := by
  have h := Chain.expect_total (lam := lam) (N := N)
  rw [Chain.expect_add, Chain.expect_add] at h
  linarith

private theorem survivor_mean (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => expect lam N (fun x => (S x : ℝ))) ~[atTop]
      fun N => Real.Gamma (lam + 1) * (N : ℝ) ^ (1 - lam) := by
  simpa only [mul_comm] using theorem5_i_mean_proof lam h0 h1

private theorem infected_mean (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => expect lam N (fun x => (I x : ℝ))) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  convert Est.expect_infected_subcritical_asymptotic lam h0 h1 using 1
  funext N
  ring

private theorem div_pow_equiv {f : ℕ → ℝ} {a c : ℝ}
    (hf : f ~[atTop] fun N => c * (N : ℝ) ^ a) (b : ℝ) :
    (fun N => f N / (N : ℝ) ^ b) ~[atTop] fun N => c * (N : ℝ) ^ (a - b) := by
  have h := hf.div (IsEquivalent.refl (u := fun N : ℕ => (N : ℝ) ^ b) (l := atTop))
  refine h.congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [Pi.div_apply, mul_div_assoc, Real.rpow_sub (Nat.cast_pos.mpr hN)]

private theorem pow_littleO {a b c d : ℝ} (hab : a < b) (hd : d ≠ 0) :
    (fun N : ℕ => c * (N : ℝ) ^ a) =o[atTop] fun N => d * (N : ℝ) ^ b := by
  apply isLittleO_of_tendsto'
    ((eventually_gt_atTop (0 : ℕ)).mono fun N hN h =>
      (mul_ne_zero hd (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne' h).elim)
  have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  apply ((hp.const_mul (c / d)).congr' ?_).trans (by rw [mul_zero])
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hN)]
  ring

private theorem coeff_pow_tendsto_top {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun N : ℕ => c * (N : ℝ) ^ a) atTop atTop :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

private theorem gamma_survivor_pos {lam : ℝ} (h0 : 0 < lam) :
    0 < Real.Gamma (lam + 1) :=
  Real.Gamma_pos_of_pos (by positivity)

private theorem gamma_infected_pos {lam : ℝ} (h0 : 0 < lam) :
    0 < 1 / 2 * Real.Gamma (1 + 1 / lam) :=
  mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))

private theorem deficit_of_sum {lam c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (h : (fun N => expect lam N (fun x => (S x : ℝ)) + expect lam N (fun x => (I x : ℝ)))
      ~[atTop] fun N => c * (N : ℝ) ^ a) :
    (fun N : ℕ => (N : ℝ) - expect lam N (fun x => (R x : ℝ))) ~[atTop]
      fun N => c * (N : ℝ) ^ a := by
  have htop : Tendsto (norm ∘ fun N : ℕ => c * (N : ℝ) ^ a) atTop atTop := by
    refine (coeff_pow_tendsto_top ha hc).congr fun N => ?_
    exact (Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))).symm
  simp_rw [deficit_mean]
  simpa only [sub_eq_add_neg] using
    h.add_const_of_norm_tendsto_atTop (c := -2) htop

/-- Below the golden threshold the survivor count gives the leading recovered deficit. -/
theorem theorem6_i_below_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < goldenThreshold) :
    (fun N : ℕ => (N : ℝ) - expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => Real.Gamma (lam + 1) * (N : ℝ) ^ (1 - lam) := by
  have hlt := h1.trans golden_bounds.2
  have hgap : 2 - 1 / lam < 1 - lam := by
    apply sub_neg.mp
    rw [exponent_gap h0]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h1)
      (by linarith [golden_bounds.1])) h0
  apply deficit_of_sum (gamma_survivor_pos h0) (sub_pos.mpr hlt)
  exact (survivor_mean lam h0 hlt).add_isLittleO
    ((infected_mean lam h0 hlt).isBigO.trans_isLittleO
      (pow_littleO hgap (gamma_survivor_pos h0).ne'))

/-- At the golden threshold the survivor and infected counts contribute at the same order. -/
theorem theorem6_i_at_proof :
    (fun N : ℕ => (N : ℝ) - expect goldenThreshold N fun x => (R x : ℝ)) ~[atTop]
      fun N => (1 / 2 * Real.Gamma (1 + 1 / goldenThreshold) +
        Real.Gamma (goldenThreshold + 1)) * (N : ℝ) ^ ((3 - Real.sqrt 5) / 2) := by
  obtain ⟨h0, h1⟩ := golden_bounds
  have he : 2 - 1 / goldenThreshold = 1 - goldenThreshold := by
    apply sub_eq_zero.mp
    rw [exponent_gap h0, sub_self, zero_mul, zero_div]
  have hs : 1 - goldenThreshold = (3 - Real.sqrt 5) / 2 := by
    unfold goldenThreshold
    ring
  rw [← hs]
  apply deficit_of_sum (add_pos (gamma_infected_pos h0) (gamma_survivor_pos h0)) (sub_pos.mpr h1)
  have hi := infected_mean goldenThreshold h0 h1
  rw [he] at hi
  have hsum := IsEquivalent.add_add_of_nonneg (fun N => mul_nonneg
      (gamma_survivor_pos h0).le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun N => mul_nonneg (gamma_infected_pos h0).le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (survivor_mean goldenThreshold h0 h1) hi
  convert hsum using 1
  funext N
  change _ = Real.Gamma (goldenThreshold + 1) * (N : ℝ) ^ (1 - goldenThreshold) +
    1 / 2 * Real.Gamma (1 + 1 / goldenThreshold) * (N : ℝ) ^ (1 - goldenThreshold)
  ring

private theorem exponent_lt_above {lam : ℝ} (h : goldenThreshold < lam) :
    1 - lam < 2 - 1 / lam := by
  have h0 := golden_bounds.1.trans h
  apply sub_pos.mp
  rw [exponent_gap h0]
  exact div_pos (mul_pos (sub_pos.mpr h) (by linarith [golden_bounds.1])) h0

/-- Above the golden threshold the infected count gives the leading recovered deficit. -/
theorem theorem6_i_above_proof (lam : ℝ) (h0 : goldenThreshold < lam) (h1 : lam < 1) :
    (fun N : ℕ => (N : ℝ) - expect lam N fun x => (R x : ℝ)) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  have hp := golden_bounds.1.trans h0
  have hgap := exponent_lt_above h0
  apply deficit_of_sum (gamma_infected_pos hp) ((sub_pos.mpr h1).trans hgap)
  exact ((survivor_mean lam hp h1).isBigO.trans_isLittleO
    (pow_littleO hgap (gamma_infected_pos hp).ne')).add_isEquivalent (infected_mean lam hp h1)

private theorem abs_deficit_moment_bounds (lam : ℝ) (N : ℕ) :
    let d := (N : ℝ) ^ (1 - lam)
    let m := ((N : ℝ) - expect lam N (fun x => (R x : ℝ))) / d
    let μ := lawOf lam N (fun x => ((N : ℝ) - R x) / d)
    m ≤ (∫ x, |x| ^ (1 : ℝ) ∂(μ : Measure ℝ)) ∧
      (∫ x, |x| ^ (1 : ℝ) ∂(μ : Measure ℝ)) ≤ m + 4 / d := by
  dsimp only
  let d := (N : ℝ) ^ (1 - lam)
  let f : State → ℝ := fun x => ((N : ℝ) - R x) / d
  change _ ≤ (∫ x, |x| ^ (1 : ℝ) ∂((finalLaw lam N : Measure State).map f)) ∧
    (∫ x, |x| ^ (1 : ℝ) ∂((finalLaw lam N : Measure State).map f)) ≤ _
  simp only [Real.rpow_one]
  rw [integral_map Measurable.of_discrete.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun x : ℝ => |x|) ((finalLaw lam N : Measure State).map f))]
  change _ ≤ expect lam N (fun x => |f x|) ∧ expect lam N (fun x => |f x|) ≤ _
  have hf : expect lam N f = ((N : ℝ) - expect lam N (fun x => (R x : ℝ))) / d := by
    simpa only [f, expect, integral_div] using
      congrArg (· / d) (Chain.expect_N_sub_R (lam := lam) (N := N))
  rw [← hf]
  constructor
  · exact integral_mono (Chain.final_integrable f) (Chain.final_integrable _)
      (fun x => le_abs_self (f x))
  · rw [← Chain.expect_const (lam := lam) (N := N) (4 / d), ← Chain.expect_add]
    rw [Chain.expect_eq_sum, Chain.expect_eq_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ (final lam N).support
    · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      have h := Chain.final_total_cast hx
      have hl : -(2 : ℝ) ≤ (N : ℝ) - R x := by
        linarith [Nat.cast_nonneg (α := ℝ) (S x), Nat.cast_nonneg (α := ℝ) (I x)]
      have hd : 0 ≤ d := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hlow : -(2 / d) ≤ f x := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hl hd
      have hnonneg : 0 ≤ 2 / d := div_nonneg (by norm_num) hd
      have hfour : 4 / d = 2 / d + 2 / d := by rw [← add_div]; norm_num
      rw [hfour, abs_le]
      constructor <;> linarith
    · have hzero : (final lam N) x = 0 := by
        simpa only [PMF.mem_support_iff, not_not] using hx
      simp [hzero]

/-- The subcritical recovered-deficit laws converge in first moment exactly below the threshold. -/
theorem theorem6_i_lp_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInLp 1 (fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) ↔ lam < goldenThreshold := by
  let μs := fun N => lawOf lam N fun x => ((N : ℝ) - R x) / (N : ℝ) ^ (1 - lam)
  let m := fun N : ℕ => ((N : ℝ) - expect lam N (fun x => (R x : ℝ))) / (N : ℝ) ^ (1 - lam)
  have hd : ConvInDist μs (powExpLaw lam) := theorem3_i_proof lam h0 h1
  have hp : -1 < 1 * lam := by linarith
  have hμ := GammaMoments.integrable_powExpLaw_rpow hp
  have hΓ := GammaMoments.integral_powExpLaw_rpow hp
  rw [one_mul, add_comm 1 lam] at hΓ
  constructor
  · intro hLp
    by_contra! h
    let D : ℝ := 1 / 2 * Real.Gamma (1 + 1 / lam)
    have hD : 0 < D := gamma_infected_pos h0
    let c := Real.Gamma (lam + 1) + D / 2
    have hc : (∫ x, |x| ^ (1 : ℝ) ∂(powExpLaw lam : Measure ℝ)) < c := by
      rw [hΓ]
      dsimp [c]
      linarith
    have hm : ∀ᶠ N in atTop, c ≤ m N := by
      rcases h.eq_or_lt with he | hlt
      · subst lam
        have ha : (3 - Real.sqrt 5) / 2 = 1 - goldenThreshold := by
          unfold goldenThreshold
          ring
        have ht := div_pow_equiv theorem6_i_at_proof (1 - goldenThreshold)
        rw [ha] at ht
        simp only [sub_self, Real.rpow_zero, mul_one] at ht
        apply (ht.tendsto_const.eventually (lt_mem_nhds ?_)).mono fun _ hN => hN.le
        change Real.Gamma (goldenThreshold + 1) + D / 2 <
          D + Real.Gamma (goldenThreshold + 1)
        linarith
      · have ht := div_pow_equiv (theorem6_i_above_proof lam hlt h1) (1 - lam)
        have htop : Tendsto m atTop atTop :=
          ht.symm.tendsto_atTop (coeff_pow_tendsto_top (sub_pos.mpr (exponent_lt_above hlt)) hD)
        exact htop.eventually_ge_atTop c
    exact not_convInLp_of_liminf_gt 1 μs (powExpLaw lam) hd hμ c hc
      (hm.mono fun N hN => hN.trans (abs_deficit_moment_bounds lam N).1) hLp
  · intro h
    refine ⟨hd, fun N => Chain.lawOf_abs_rpow_integrable _ 1, hμ, ?_⟩
    rw [hΓ]
    have hm := div_pow_equiv (theorem6_i_below_proof lam h0 h) (1 - lam)
    simp only [sub_self, Real.rpow_zero, mul_one] at hm
    have ht : Tendsto m atTop (𝓝 (Real.Gamma (lam + 1))) := hm.tendsto_const
    have hu := ht.add (T3.const_div_pow_tendsto (sub_pos.mpr h1) 4)
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu
      (fun N => (abs_deficit_moment_bounds lam N).1)
      (fun N => (abs_deficit_moment_bounds lam N).2)

end ChaseEscape.Thm
