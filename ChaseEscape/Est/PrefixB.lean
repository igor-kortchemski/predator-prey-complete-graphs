module

public import ChaseEscape.Est.Cor44
public import ChaseEscape.Est.ThreeRanges

/-! A crossing restricts the remaining race to a comparison of independent unused blocks. -/

public section

open MeasureTheory ProbabilityTheory Set Real Finset

namespace ChaseEscape.Est

private def shiftBirth (k : ℕ) (ω : ClockSpace) : ClockSpace :=
  (ω.1, fun i => ω.2 (k + i))

private theorem measurable_shiftBirth (k : ℕ) : Measurable (shiftBirth k) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply _).comp measurable_snd)

private theorem map_shiftBirth (k : ℕ) : clockMeasure.map (shiftBirth k) = clockMeasure := by
  let L : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure 1
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun x i => x (k + i)
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hL : HasLaw (f ∘ Prod.snd : ClockSpace → ℕ → ℝ) L clockMeasure := by
    exact K1.hasLaw_coordinate_family (f := fun i : ℕ => (1, k + i)) (by
      intro i j h
      simpa using congrArg Prod.snd h)
  have hS : clockMeasure.map Prod.snd = L := by
    change (L.prod L).map Prod.snd = L
    simp [Measure.map_snd_prod]
  have he : L.map f = L := by
    calc
      _ = (clockMeasure.map Prod.snd).map f := congrArg (Measure.map f) hS.symm
      _ = L := (Measure.map_map hf measurable_snd).trans hL.map_eq
  change (L.prod L).map (Prod.map id f) = L.prod L
  rw [← Measure.map_prod_map L L measurable_id hf, Measure.map_id, he]

private def prefixIndices (N k : ℕ) : Set (Fin 2 × ℕ) :=
  {p | if p.1 = 0 then N - k ≤ p.2 else p.2 < k}

private noncomputable def fill (A : Set (Fin 2 × ℕ)) (x : A → ℝ) : ClockSpace := by
  classical
  exact (fun i => if h : (0, i) ∈ A then x ⟨(0, i), h⟩ else 0,
    fun i => if h : (1, i) ∈ A then x ⟨(1, i), h⟩ else 0)

private theorem measurable_fill (A : Set (Fin 2 × ℕ)) : Measurable (fill A) := by
  classical
  apply Measurable.prodMk <;> apply measurable_pi_iff.mpr <;> intro i <;>
    split
  all_goals first | exact measurable_pi_apply _ | exact measurable_const

private theorem indep_prefix_remaining (lam : ℝ) (N k : ℕ) :
    IndepFun (fun ω => sigma lam N k ω - rho k ω)
      (fun ω => rho (N - k) (shiftBirth k ω) - sigma lam (N - k) (N - k) ω)
      clockMeasure := by
  classical
  let A := prefixIndices N k
  let M := N - k
  have hi := K1.indepFun_disjoint_coordinates
    (show Disjoint A Aᶜ from disjoint_compl_right)
  have h := hi.comp
    (φ := fun x => sigma lam N k (fill A x) - rho k (fill A x))
    (ψ := fun x => rho M (shiftBirth k (fill Aᶜ x)) - sigma lam M M (fill Aᶜ x))
    (((K1.measurable_sigma lam N k).comp (measurable_fill A)).sub
      ((K1.measurable_rho k).comp (measurable_fill A)))
    (((K1.measurable_rho M).comp ((measurable_shiftBirth k).comp (measurable_fill Aᶜ))).sub
      ((K1.measurable_sigma lam M M).comp (measurable_fill Aᶜ)))
  convert h using 1
  · funext ω
    change _ = sigma lam N k (fill A _) - rho k (fill A _)
    congr 1
    · unfold sigma
      apply Finset.sum_congr rfl
      intro i hi
      have ha : (0, i) ∈ A := by simpa [A, prefixIndices] using (Finset.mem_Ico.mp hi).1
      simp [fill, ha, K1.coordinate]
    · unfold rho
      apply Finset.sum_congr rfl
      intro i hi
      have ha : (1, i) ∈ A := by simpa [A, prefixIndices] using Finset.mem_range.mp hi
      simp [fill, ha, K1.coordinate]
  · funext ω
    change _ = rho M (shiftBirth k (fill Aᶜ _)) - sigma lam M M (fill Aᶜ _)
    congr 1
    · unfold rho
      apply Finset.sum_congr rfl
      intro i _
      have ha : (1, k + i) ∉ A := by
        change ¬ (if (1 : Fin 2) = 0 then N - k ≤ k + i else k + i < k)
        simp
      simp [shiftBirth, fill, ha, K1.coordinate]
    · unfold sigma
      apply Finset.sum_congr rfl
      intro i hi
      have ha : (0, i) ∉ A := by
        change ¬ N - k ≤ i
        exact not_le.mpr (Finset.mem_Ico.mp hi).2
      simp [fill, ha, K1.coordinate]

private theorem remaining_birth_le {N k : ℕ} (hkN : k ≤ N) {ω : ClockSpace}
    (hω : ∀ i, 0 ≤ ω.2 i) :
    rho N ω - rho k ω ≤ rho (N - k) (shiftBirth k ω) := by
  let f := fun i : ℕ => ω.2 i / ((i : ℝ) + 1)
  have he : rho N ω - rho k ω = ∑ i ∈ range (N - k), f (k + i) := by
    change (∑ i ∈ range N, f i) - (∑ i ∈ range k, f i) = _
    conv_lhs => rw [← Nat.add_sub_of_le hkN, sum_range_add]
    rw [add_sub_cancel_left]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_left (hω _) (by positivity) (by push_cast; linarith)

private theorem remaining_death_eq (lam : ℝ) (N k : ℕ) (ω : ClockSpace) :
    sigma lam N N ω - sigma lam N k ω = sigma lam (N - k) (N - k) ω := by
  simp only [sigma, Nat.sub_self, Nat.Ico_zero_eq_range]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le N k), add_sub_cancel_right]

/-- On a prefix crossing, the chance of finishing deaths first is bounded by the
crossing probability times the unconditioned race probability at the remaining size. -/
theorem PrefixB.measureReal_joint_le (lam : ℝ) {N k : ℕ} (hkN : k ≤ N) :
    clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧ rho k ω < sigma lam N k ω} ≤
      clockMeasure.real (A2.crossing lam N k) *
        clockMeasure.real {ω | sigma lam (N - k) (N - k) ω < rho (N - k) ω} := by
  let M := N - k
  let A := A2.crossing lam N k
  let B : Set ClockSpace := {ω | sigma lam M M ω < rho M (shiftBirth k ω)}
  have hμ : clockMeasure.real (A ∩ B) = clockMeasure.real A * clockMeasure.real B := by
    have h := (indep_prefix_remaining lam N k).measure_inter_preimage_eq_mul
      (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    have hA : A = (fun ω => sigma lam N k ω - rho k ω) ⁻¹' Ioi 0 := by
      ext ω
      exact sub_pos.symm
    have hB : B = (fun ω => rho M (shiftBirth k ω) - sigma lam M M ω) ⁻¹' Ioi 0 := by
      ext ω
      exact sub_pos.symm
    rw [hA, hB]
    exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul
  have hshift : clockMeasure.real B =
      clockMeasure.real {ω | sigma lam M M ω < rho M ω} := by
    change clockMeasure.real (shiftBirth k ⁻¹' {ω | sigma lam M M ω < rho M ω}) = _
    rw [← map_measureReal_apply (measurable_shiftBirth k)
      (measurableSet_lt (K1.measurable_sigma lam M M) (K1.measurable_rho M)), map_shiftBirth]
  rw [← hshift, ← hμ]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [K1.ae_positive] with ω hω h
  change sigma lam N N ω < rho N ω ∧ rho k ω < sigma lam N k ω at h
  refine ⟨h.2, ?_⟩
  change sigma lam M M ω < rho M (shiftBirth k ω)
  rw [← remaining_death_eq lam N k]
  exact (by linarith [h.1, h.2] : sigma lam N N ω - sigma lam N k ω < rho N ω - rho k ω).trans_le
    (remaining_birth_le hkN fun i => (hω.2 i).le)

/-- The prefix bound with the Gamma estimate for the race at the remaining size. -/
theorem PrefixB.measureReal_joint_le_gamma (lam : ℝ) (hlam : 0 < lam) {N k : ℕ} (hkN : k < N) :
    clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧ rho k ω < sigma lam N k ω} ≤
      clockMeasure.real (A2.crossing lam N k) *
        ((N - k : ℕ) * Gamma (1 + 1 / lam) * ((N - k : ℕ) : ℝ) ^ (-(1 / lam))) :=
  (PrefixB.measureReal_joint_le lam hkN.le).trans
    (mul_le_mul_of_nonneg_left (Cor44.measureReal_race_le lam hlam (by omega)) measureReal_nonneg)

end ChaseEscape.Est
