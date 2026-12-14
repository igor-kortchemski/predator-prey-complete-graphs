module

public import ChaseEscape.Calc.ScalarLimits
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Chernoff bounds for truncated death epochs -/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace ChaseEscape.A1

/-- The moment-generating function of a death epoch below all its gap rates. -/
theorem mgf_sigma (lam : ℝ) (N k : ℕ) {t : ℝ}
    (hlam : 0 < lam)
    (ht : ∀ i ∈ Finset.Ico (N - k) N, t < lam * ((i : ℝ) + 1)) :
    mgf (sigma lam N k) clockMeasure t =
      ∏ i ∈ Finset.Ico (N - k) N,
        (lam * ((i : ℝ) + 1)) / (lam * ((i : ℝ) + 1) - t) := by
  have hp (i : ℕ) : 0 < lam * ((i : ℝ) + 1) := by positivity
  have he : sigma lam N k = fun ω =>
      ∑ i ∈ Finset.Ico (N - k) N,
        (1 / (lam * ((i : ℝ) + 1))) * K1.coordinate (0, i) ω := by
    funext ω
    simp [sigma, K1.coordinate, div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [he, E3.mgf_clock_sum]
  · apply Finset.prod_congr rfl
    intro i hi
    have hc : 0 < lam * ((i : ℝ) + 1) - t := sub_pos.mpr (ht i hi)
    have hc' : 0 < 1 - t * (1 / (lam * ((i : ℝ) + 1))) := by
      rw [mul_one_div, sub_pos, div_lt_iff₀ (hp i), one_mul]
      exact ht i hi
    field_simp [(hp i).ne', hc.ne', hc'.ne']
  · intro i hi
    rw [mul_one_div, div_lt_iff₀ (hp i), one_mul]
    exact ht i hi

/-- The death epoch and the birth epoch use independent streams. -/
theorem indepFun_sigma_rho (lam : ℝ) (N k l : ℕ) :
    IndepFun (sigma lam N k) (rho l) clockMeasure := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact indepFun_prod
    (μ := Measure.infinitePi fun _ : ℕ => expMeasure 1)
    (ν := Measure.infinitePi fun _ : ℕ => expMeasure 1)
    (X := fun x => sigma lam N k (x, 0)) (Y := fun y => rho l (0, y))
    ((K1.measurable_sigma lam N k).comp (by fun_prop))
    ((K1.measurable_rho l).comp (by fun_prop))

/-- Chernoff's bound for an epoch difference, with separated clock moments. -/
theorem measure_rho_sub_lt_sigma_le (lam : ℝ) (N k l : ℕ) (h : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hσ : 0 < mgf (sigma lam N k) clockMeasure t) :
    clockMeasure.real {ω | rho l ω - h < sigma lam N k ω} ≤
      exp (t * h) * mgf (sigma lam N k) clockMeasure t * mgf (rho l) clockMeasure (-t) := by
  let X := sigma lam N k
  let Y : ClockSpace → ℝ := fun ω => -rho l ω
  have hY : mgf Y clockMeasure t = mgf (rho l) clockMeasure (-t) := by
    simp [Y, mgf, mul_neg, neg_mul]
  have hi : IndepFun X Y clockMeasure := by
    simpa only [X, Y, Function.comp_def, Pi.neg_apply, id_eq] using
      (indepFun_sigma_rho lam N k l).comp measurable_id (measurable_id.neg)
  have hy : 0 < mgf Y clockMeasure t := by
    rw [hY, E3.mgf_rho_neg _ ht]
    exact Finset.prod_pos fun i _ => div_pos (by positivity) (by positivity)
  have hmgf : mgf (X + Y) clockMeasure t = mgf X clockMeasure t * mgf Y clockMeasure t :=
    hi.mgf_add (mgf_pos_iff.mp hσ).aestronglyMeasurable
      (mgf_pos_iff.mp hy).aestronglyMeasurable
  have hint : Integrable (fun ω => exp (t * (X + Y) ω)) clockMeasure :=
    mgf_pos_iff.mp (by rw [hmgf]; exact mul_pos hσ hy)
  calc
    _ ≤ clockMeasure.real {ω | -h ≤ (X + Y) ω} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change rho l ω - h < sigma lam N k ω at hω
      change -h ≤ sigma lam N k ω + -rho l ω
      linarith
    _ ≤ exp (-t * -h) * mgf (X + Y) clockMeasure t :=
      measure_ge_le_exp_mul_mgf _ ht hint
    _ = _ := by rw [hmgf, hY, neg_mul_neg, mul_assoc]

private theorem death_product_le (N j m : ℕ) (hj : 1 ≤ j) (hmj : 2 * m ≤ j)
    (hjN : j ≤ N + 1) :
    (∏ i ∈ Finset.Ico (j - 1) N, ((i : ℝ) + 1) / ((i : ℝ) + 1 - m)) ≤
      (2 * (N : ℝ) / j) ^ m := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, pow_zero]
    rw [Finset.prod_congr rfl (fun (i : ℕ) _ => div_self (by positivity : (i : ℝ) + 1 ≠ 0))]
    simp
  | succ m ih =>
    have h₁ : 2 * m ≤ j := by omega
    let f (i : ℕ) : ℝ := (i : ℝ) - m
    have hsplit (i : ℕ) (hi : i ∈ Finset.Ico (j - 1) N) :
        ((i : ℝ) + 1) / ((i : ℝ) + 1 - ((m + 1 : ℕ) : ℝ)) =
          (((i : ℝ) + 1) / ((i : ℝ) + 1 - m)) * (f (i + 1) / f i) := by
      have hir : (m : ℝ) + 1 ≤ i := by
        exact_mod_cast (show m + 1 ≤ i by have := (Finset.mem_Ico.mp hi).1; omega)
      have hd : 0 < (i : ℝ) - m := by linarith
      have hd' : 0 < (i : ℝ) + 1 - m := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one, show ∀ x y : ℝ, x + 1 - (y + 1) = x - y
        from fun _ _ => by ring]
      field_simp [hd.ne', hd'.ne']
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have htel (a b : ℕ) (ha : m < a) (hab : a ≤ b) :
        (∏ i ∈ Finset.Ico a b, f (i + 1) / f i) = f b / f a := by
      have hfa : f a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
      induction b, hab using Nat.le_induction with
      | base => simp [hfa]
      | succ b hab ih =>
        rw [Finset.prod_Ico_succ_top hab, ih]
        have hb : f b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ha.trans_le hab).ne')
        field_simp [hfa, hb]
    have ha : m < j - 1 := by omega
    rw [htel _ _ ha (by omega), pow_succ]
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
    have hNr : 0 ≤ (N : ℝ) := by positivity
    have hhalf : (j : ℝ) / 2 ≤ f (j - 1) := by
      have h := (show (2 : ℝ) * ((m : ℝ) + 1) ≤ j by exact_mod_cast hmj)
      dsimp [f]
      rw [Nat.cast_sub hj, Nat.cast_one]
      linarith
    have hpos : 0 < f (j - 1) := by linarith
    have hratio : f N / f (j - 1) ≤ 2 * (N : ℝ) / j := by
      rw [div_le_div_iff₀ hpos hjr]
      have h := mul_le_mul_of_nonneg_left hhalf hNr
      have hm : 0 ≤ (m : ℝ) := by positivity
      have := mul_nonneg hm hjr.le
      dsimp [f]
      nlinarith
    have hn : 0 ≤ f N / f (j - 1) := by
      apply div_nonneg _ hpos.le
      exact sub_nonneg.mpr (by exact_mod_cast (show m ≤ N by omega))
    exact mul_le_mul (ih h₁) hratio hn (by positivity)

/-- The initial death epoch with N-j+1 jumps is a difference of two cumulative epochs. -/
theorem sigma_truncated_eq_sub (lam : ℝ) {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N)
    (ω : ClockSpace) :
    sigma lam N (N - j + 1) ω = sigma lam N N ω - sigma lam (j - 1) (j - 1) ω := by
  unfold sigma
  rw [show N - (N - j + 1) = j - 1 by omega, Nat.sub_self, Nat.sub_self]
  rw [← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ j - 1) (by omega : j - 1 ≤ N)]
  ring

/-- Estimate (A) for a truncated death epoch against an independent birth epoch. -/
theorem measure_death_block_gt (lam : ℝ) (hlam : 0 < lam) {m j N l : ℕ}
    (hm : 1 ≤ m) (hmj : 2 * m ≤ j) (hjN : j ≤ N) (hl : 1 ≤ l)
    (h : ℝ) (_hh : 0 ≤ h) :
    clockMeasure.real {ω | rho l ω - h < sigma lam N (N - j + 1) ω} ≤
      exp ((m : ℝ) * lam * h) * Gamma (1 + (m : ℝ) * lam) *
        (l : ℝ) ^ (-((m : ℝ) * lam)) * (2 * (N : ℝ) / j) ^ m := by
  let t : ℝ := (m : ℝ) * lam
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hj : 1 ≤ j := by omega
  have he : N - (N - j + 1) = j - 1 := by omega
  have hi (i : ℕ) (hi : i ∈ Finset.Ico (j - 1) N) : (m : ℝ) < (i : ℝ) + 1 := by
    have hi' : m < i + 1 := by have := (Finset.mem_Ico.mp hi).1; omega
    exact_mod_cast hi'
  have hmgf : mgf (sigma lam N (N - j + 1)) clockMeasure t =
      ∏ i ∈ Finset.Ico (j - 1) N, ((i : ℝ) + 1) / ((i : ℝ) + 1 - m) := by
    rw [mgf_sigma lam N (N - j + 1) hlam, he]
    · apply Finset.prod_congr rfl
      intro i _
      dsimp [t]
      rw [mul_comm (m : ℝ) lam, ← mul_sub, mul_div_mul_left _ _ hlam.ne']
    · rw [he]
      intro i his
      simpa only [t, mul_comm (m : ℝ) lam] using mul_lt_mul_of_pos_left (hi i his) hlam
  have hpos : 0 < mgf (sigma lam N (N - j + 1)) clockMeasure t := by
    rw [hmgf]
    exact Finset.prod_pos fun i his => div_pos (by positivity) (sub_pos.mpr (hi i his))
  calc
    _ ≤ exp (t * h) * mgf (sigma lam N (N - j + 1)) clockMeasure t *
        mgf (rho l) clockMeasure (-t) := measure_rho_sub_lt_sigma_le lam N _ l h ht hpos
    _ ≤ exp (t * h) * (2 * (N : ℝ) / j) ^ m * (Gamma (1 + t) * (l : ℝ) ^ (-t)) := by
      apply mul_le_mul
      · rw [hmgf]
        exact mul_le_mul_of_nonneg_left (death_product_le N j m hj hmj (by omega))
          (exp_pos _).le
      · exact E3.mgf_rho_neg_le ht hl
      · rw [E3.mgf_rho_neg _ ht]
        exact Finset.prod_nonneg fun i _ => div_nonneg (by positivity) (by positivity)
      · positivity
    _ = _ := by ring

end ChaseEscape.A1
