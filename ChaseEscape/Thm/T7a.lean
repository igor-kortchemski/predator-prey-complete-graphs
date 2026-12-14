module

public import ChaseEscape.Est.RelativeC

/-! The mean number of infected vertices in the subcritical regime. -/

public section

open Filter Real Asymptotics
open scoped Topology

namespace ChaseEscape.Thm

open ChaseEscape Est

/-- Theorem 7 (i), `0 < λ < 1/2`: `E[I^(N)] → 0`. -/
theorem theorem7_i_below_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1 / 2) :
    Tendsto (fun N => expect lam N fun x => (I x : ℝ)) atTop (𝓝 0) := by
  have h1' : lam < 1 := by linarith
  have ha : 2 < 1 / lam := (lt_div_iff₀ h0).mpr (by linarith)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (2 - 1 / lam)) atTop (𝓝 0) := by
    rw [show 2 - 1 / lam = -(1 / lam - 2) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have hmean := expect_infected_subcritical_asymptotic lam h0 h1'
  apply hmean.symm.tendsto_nhds
  simpa using hpow.const_mul (Gamma (1 + 1 / lam) / 2)

/-- Theorem 7 (i), `λ = 1/2`: `E[I^(N)] → 1`. -/
theorem theorem7_i_at_proof :
    Tendsto (fun N => expect (1 / 2) N fun x => (I x : ℝ)) atTop (𝓝 1) := by
  have hmean := expect_infected_subcritical_asymptotic (1 / 2) (by norm_num) (by norm_num)
  apply hmean.symm.tendsto_nhds
  convert tendsto_const_nhds (x := (1 : ℝ)) using 1
  funext N
  norm_num [Real.Gamma_nat_eq_factorial]

/-- Theorem 7 (i), `1/2 < λ < 1`: `E[I^(N)] ∼ ½ Γ(1 + 1/λ) N^{2-1/λ}`. -/
theorem theorem7_i_above_proof (lam : ℝ) (h0 : 1 / 2 < lam) (h1 : lam < 1) :
    (fun N => expect lam N fun x => (I x : ℝ)) ~[atTop]
      fun N => 1 / 2 * Real.Gamma (1 + 1 / lam) * (N : ℝ) ^ (2 - 1 / lam) := by
  have hlam : 0 < lam := by linarith
  convert expect_infected_subcritical_asymptotic lam hlam h1 using 1
  funext N
  ring

end ChaseEscape.Thm
