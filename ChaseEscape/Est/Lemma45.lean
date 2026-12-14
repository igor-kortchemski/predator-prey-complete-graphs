module

public import ChaseEscape.Est.PrefixB

/-! The first crossing has a vanishing relative contribution to the final epoch race. -/

public section

open MeasureTheory Filter Asymptotics Real

namespace ChaseEscape.Est

/-- Lemma 4.5. -/
theorem lemma4_5_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧ rho 1 ω < sigma lam N 1 ω})
      =o[atTop] fun N => (N : ℝ) ^ (1 - 1 / lam) := by
  let a : ℝ := 1 / lam
  have ha : 1 < a := (lt_div_iff₀ h0).mpr (by simpa using h1)
  let G := Gamma (1 + a)
  have hG : 0 < G := Gamma_pos_of_pos (by linarith)
  let C := 8 / lam * (G / (2 : ℝ) ^ (1 - a))
  have hC : 0 < C := by dsimp [C]; positivity
  refine IsLittleO.of_bound fun c hc => ?_
  have hlarge : ∀ᶠ N : ℕ in atTop, C / c ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlarge] with N hN hlarge
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : 0 < (N : ℝ) - 1 := by linarith
  have hr := PrefixB.measureReal_joint_le_gamma lam h0 (show 1 < N by omega)
  have hs := A2.small_crossing lam h0 (k := 1) (show 0 < N by omega)
    (show ((1 : ℕ) : ℝ) ≤ (N : ℝ) / 2 by simp only [Nat.cast_one]; linarith)
  simp only [Nat.cast_one, mul_one, pow_one] at hs
  rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one] at hr
  have hpow : ((N : ℝ) - 1) ^ (1 - a) ≤ ((N : ℝ) / 2) ^ (1 - a) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [norm_of_nonneg measureReal_nonneg, norm_of_nonneg (rpow_nonneg hn.le _)]
  calc
    _ ≤ clockMeasure.real (A2.crossing lam N 1) *
        (((N : ℝ) - 1) * G * ((N : ℝ) - 1) ^ (-a)) := hr
    _ = clockMeasure.real (A2.crossing lam N 1) * (G * ((N : ℝ) - 1) ^ (1 - a)) := by
      rw [rpow_sub hm, rpow_one, rpow_neg hm.le]
      ring
    _ ≤ (8 / (lam * N)) * (G * ((N : ℝ) / 2) ^ (1 - a)) :=
      mul_le_mul hs (mul_le_mul_of_nonneg_left hpow hG.le) (by positivity) (by positivity)
    _ = (C / N) * (N : ℝ) ^ (1 - a) := by
      rw [div_rpow hn.le (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [C]
      ring
    _ ≤ c * (N : ℝ) ^ (1 - a) :=
      mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hn).mpr (by simpa only [mul_comm c] using (div_le_iff₀ hc).mp hlarge))
        (rpow_nonneg hn.le _)

end ChaseEscape.Est
