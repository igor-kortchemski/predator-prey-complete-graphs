module

public import ChaseEscape.Yule.Prop13
public import ChaseEscape.Yule.Renewal

/-! # Kendall's time-change theorem -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace ChaseEscape.Yule

private instance : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure one_pos

private def shift (ω : ℕ → ℝ) : ℕ → ℝ := fun i => ω (i + 1)

private def after (j : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range j, ω (i + 1)

@[fun_prop] private lemma measurable_shift : Measurable (shift : (ℕ → ℝ) → (ℕ → ℝ)) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1)

private lemma H_eq_add_after (j : ℕ) (ω : ℕ → ℝ) :
    Y3.H j ω = ω 0 + after j ω := by
  rw [Y3.H, Finset.sum_range_succ', after, add_comm]

private lemma kendallCount_time_change {lam : ℝ} (hlam : 0 < lam) {ω : ℕ → ℝ}
    (hω : ∀ i, 0 < ω i) {t : ℝ} (ht : 0 < t) :
    Y3.kendallCount lam ω (1 / lam * Real.log (1 + t / ω 0)) =
      1 + poissonProc (shift ω) t := by
  have hafter (j : ℕ) : 0 ≤ after j ω :=
    Finset.sum_nonneg fun i _ => (hω (i + 1)).le
  have hH (j : ℕ) : 0 < Y3.H j ω := by
    rw [H_eq_add_after]
    exact add_pos_of_pos_of_nonneg (hω 0) (hafter j)
  have hright : 0 < 1 + t / ω 0 :=
    add_pos zero_lt_one (div_pos ht (hω 0))
  simp only [Y3.kendallCount, poissonProc, shift]
  apply congrArg (fun z : ℕ => 1 + z)
  apply congrArg Set.ncard
  ext j
  apply and_congr_right
  intro _
  rw [one_div, Y3.Jyule, inv_mul_le_iff₀ hlam]
  have hcancel : lam * (lam⁻¹ * Real.log (1 + t / ω 0)) = Real.log (1 + t / ω 0) := by
    field_simp
  rw [hcancel, Real.log_le_log_iff (div_pos (hH j) (hω 0)) hright, H_eq_add_after]
  change (ω 0 + after j ω) / ω 0 ≤ 1 + t / ω 0 ↔ after j ω ≤ t
  rw [add_div, div_self (hω 0).ne']
  rw [add_le_add_iff_left, div_le_div_iff_of_pos_right (hω 0)]

private lemma indep_zero_shift :
    IndepFun (fun ω : ℕ → ℝ => ω 0) shift Y3.P := by
  have hd : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]
    simp
  have h := Y3.iIndepFun_kendallCoordinate.indepFun_set _ _ hd
    (fun i => measurable_pi_apply i)
  exact h.comp (measurable_pi_apply ⟨0, by simp⟩)
    (measurable_pi_iff.mpr fun i => measurable_pi_apply ⟨i + 1, ⟨i, rfl⟩⟩)

private lemma hasLaw_shift : HasLaw shift poissonGapMeasure Y3.P := by
  refine ⟨measurable_shift.aemeasurable, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective

/-- Proposition 1.4: Kendall's exponential time change turns a Yule process into a Poisson
process independent of the terminal value. -/
theorem proposition1_4_proof (lam : ℝ) (h0 : 0 < lam) (k : ℕ) (t : Fin k → ℝ)
    (ht0 : ∀ i, 0 < t i) (_ht : StrictMono t) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (yuleMeasure lam).real {ω | (∀ i, yuleProc ω
        (1 / lam * Real.log (1 + t i / yuleTerminal lam ω)) = n i) ∧ yuleTerminal lam ω ∈ B} =
      (yuleMeasure lam).real {ω | yuleTerminal lam ω ∈ B} *
        poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = n i - 1} := by
  let s : Fin k → ℝ → ℝ := fun i x => 1 / lam * Real.log (1 + t i / x)
  let m : Fin k → ℕ := fun i => n i - 1
  let C : Set (Fin k → ℕ) := {v | ∀ i, v i = n i}
  let D : Set (Fin k → ℕ) := {v | ∀ i, v i = m i}
  let S : Set ((Fin k → ℕ) × ℝ) := C ×ˢ B
  have hs (i : Fin k) : Measurable (s i) := by
    dsimp only [s]
    fun_prop
  have hC : MeasurableSet C := by
    have heq : C = ⋂ i, {v : Fin k → ℕ | v i = n i} := by
      ext v
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton (n i)).preimage (measurable_pi_apply i)
  have hD : MeasurableSet D := by
    have heq : D = ⋂ i, {v : Fin k → ℕ | v i = m i} := by
      ext v
      simp only [D, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton (m i)).preimage (measurable_pi_apply i)
  have hS : MeasurableSet S := hC.prod hB
  have htransfer := Transfer.identDistrib_counts_terminal h0 s hs
  have hleft :
      (yuleMeasure lam).real {ω | (∀ i, yuleProc ω
          (1 / lam * Real.log (1 + t i / yuleTerminal lam ω)) = n i) ∧
          yuleTerminal lam ω ∈ B} =
        Y3.P.real {ω | (∀ i, Y3.kendallCount lam ω (s i (ω 0)) = n i) ∧ ω 0 ∈ B} := by
    have he := congrArg ENNReal.toReal (htransfer.measure_mem_eq hS)
    change (yuleMeasure lam).real {ω | (∀ i, yuleProc ω
        (1 / lam * Real.log (1 + t i / yuleTerminal lam ω)) = n i) ∧
        yuleTerminal lam ω ∈ B} =
      Y3.P.real {ω | (∀ i, Y3.kendallCount lam ω (s i (ω 0)) = n i) ∧ ω 0 ∈ B} at he
    exact he
  rw [hleft]
  have hae : {ω | (∀ i, Y3.kendallCount lam ω (s i (ω 0)) = n i) ∧ ω 0 ∈ B} =ᵐ[Y3.P]
      {ω | (∀ i, poissonProc (shift ω) (t i) = m i) ∧ ω 0 ∈ B} := by
    filter_upwards [Y3.ae_pos] with ω hω
    apply propext
    apply and_congr
    · apply forall_congr'
      intro i
      rw [show s i (ω 0) = 1 / lam * Real.log (1 + t i / ω 0) from rfl,
        kendallCount_time_change h0 hω (ht0 i)]
      dsimp only [m]
      have hni := hn i
      omega
    · rfl
  rw [measureReal_def, measure_congr hae, ← measureReal_def]
  let q : (ℕ → ℝ) → (Fin k → ℕ) := fun ω i => poissonProc ω (t i)
  have hq : Measurable q := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun ω : ℕ → ℝ => poissonProc ω (t i))
    have hpair : Measurable (fun ω : ℕ → ℝ => (ω, t i)) :=
      measurable_id.prodMk measurable_const
    have hc := Renewal.measurable_poissonProc.comp hpair
    simpa only [Function.comp_def] using hc
  have hi : IndepFun (fun ω : ℕ → ℝ => ω 0) (q ∘ shift) Y3.P :=
    indep_zero_shift.comp measurable_id hq
  have hprod := hi.measure_inter_preimage_eq_mul (s := B) (t := D) hB hD
  have hjoint : {ω | (∀ i, poissonProc (shift ω) (t i) = m i) ∧ ω 0 ∈ B} =
      (q ∘ shift) ⁻¹' D ∩ (fun ω : ℕ → ℝ => ω 0) ⁻¹' B := rfl
  rw [hjoint, inter_comm, measureReal_def, hprod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]
  have hterminal : Y3.P.real ((fun ω : ℕ → ℝ => ω 0) ⁻¹' B) =
      (yuleMeasure lam).real {ω | yuleTerminal lam ω ∈ B} := by
    calc
      _ = (expMeasure 1).real B := (Y3.hasLaw_kendallCoordinate 0).measureReal_eq hB
      _ = _ := ((Transfer.hasLaw_terminal h0).measureReal_eq hB).symm
  have hshift : Y3.P.real ((q ∘ shift) ⁻¹' D) =
      poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = m i} := by
    have hD' : MeasurableSet {x : ℕ → ℝ | ∀ i, q x i = m i} := hD.preimage hq
    exact hasLaw_shift.measureReal_eq hD' 
  rw [hterminal, hshift]

end ChaseEscape.Yule
