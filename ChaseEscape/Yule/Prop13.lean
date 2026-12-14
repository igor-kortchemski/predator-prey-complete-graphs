module

public import ChaseEscape.Yule.Transfer

/-! # The geometric population law and the terminal limit of the Yule process -/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ChaseEscape.Yule

/-- Proposition 1.3(ii), the geometric population law for individual clocks. -/
theorem proposition1_3_ii_proof (lam : ℝ) (h0 : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (k : ℕ)
    (hk : 1 ≤ k) :
    (yuleMeasure lam).real {ω | yuleProc ω t = k} =
      Real.exp (-lam * t) * (1 - Real.exp (-lam * t)) ^ (k - 1) := by
  rw [Transfer.measureReal_count_eq h0]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simpa only [Nat.succ_sub_one, neg_mul] using Y3.kendallCount_prob h0 ht j

/-- Proposition 1.3(iii), almost-sure convergence to a unit exponential terminal value. -/
theorem proposition1_3_iii_proof (lam : ℝ) (h0 : 0 < lam) :
    (∀ᵐ ω ∂yuleMeasure lam,
      Tendsto (fun t : ℝ => Real.exp (-lam * t) * yuleProc ω t) atTop
        (𝓝 (yuleTerminal lam ω))) ∧
      HasLaw (yuleTerminal lam) (expMeasure 1) (yuleMeasure lam) :=
  ⟨Transfer.ae_tendsto_terminal h0, Transfer.hasLaw_terminal h0⟩

end ChaseEscape.Yule
