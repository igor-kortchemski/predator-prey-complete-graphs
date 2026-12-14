module

public import ChaseEscape.Est.Lemma31
public import ChaseEscape.Est.Band

/-! # The probability of a crossing before the final death epoch -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ChaseEscape.Est

private theorem first_crossing_probability (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    clockMeasure.real (A2.crossing lam N 1) = 1 / (1 + lam * N) := by
  let i : Fin 2 × ℕ := (1, 0)
  let j : Fin 2 × ℕ := (0, N - 1)
  let clocks := fun ω => (K1.coordinate i ω, K1.coordinate j ω)
  let win : Set (ℝ × ℝ) := {z | (lam * N) * z.1 < z.2}
  have hw : MeasurableSet win := measurableSet_lt (by fun_prop) (by fun_prop)
  have hc : Measurable clocks := (K1.measurable_coordinate i).prodMk (K1.measurable_coordinate j)
  have hind := K1.iIndepFun_coordinate.indepFun (i := i) (j := j) (by
    intro he
    have := congrArg Prod.fst he
    simp [i, j] at this)
  have hmap : clockMeasure.map clocks = (expMeasure 1).prod (expMeasure 1) := by
    rw [hind.map_prod_eq_prod_map_map (K1.measurable_coordinate i).aemeasurable
      (K1.measurable_coordinate j).aemeasurable,
      (K1.hasLaw_coordinate i).map_eq, (K1.hasLaw_coordinate j).map_eq]
  have hcross : A2.crossing lam N 1 = clocks ⁻¹' win := by
    ext ω
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      exact_mod_cast Nat.sub_add_cancel hN
    have hσ : sigma lam N 1 ω = ω.1 (N - 1) / (lam * N) := by
      rw [K1.sigma_succ lam (show 0 < N by omega), K1.sigma_zero, zero_add, hcast]
    have hρ : rho 1 ω = ω.2 0 := by simp [rho]
    change rho 1 ω < sigma lam N 1 ω ↔ (lam * N) * ω.2 0 < ω.1 (N - 1)
    rw [hρ, hσ, lt_div_iff₀ (by positivity), mul_comm (ω.2 0)]
  have hq : 0 ≤ lam * (N : ℝ) := by positivity
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hr : Measurable (fun z : ℝ × ℝ => z.2 - (lam * N) * z.1) := by fun_prop
  rw [hcross, ← map_measureReal_apply hc hw, hmap, ← Set.univ_inter win,
    ← measureReal_restrict_apply MeasurableSet.univ, ← Set.preimage_univ (f := fun z : ℝ × ℝ =>
      z.2 - (lam * N) * z.1), ← map_measureReal_apply hr MeasurableSet.univ]
  change ((((expMeasure 1).prod (expMeasure 1)).restrict
    {z | (lam * N) * z.1 < z.2}).map _).real Set.univ = _
  rw [K3.residual_map hq, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity)]
  simp

private theorem crossing_subset_ae (lam : ℝ) (h0 : 0 < lam) (N : ℕ) :
    ∀ᵐ ω ∂clockMeasure,
      (sigma lam N N ω < rho N ω ∧
        ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω) →
      ω ∈ (A2.crossing lam N 1 ∪ earlyCrossingsFrom lam N 2) ∪
        {ω | 0 < rho N ω - sigma lam N N ω ∧
          rho N ω - sigma lam N N ω ≤ 1 / Real.log N} := by
  filter_upwards [K1.ae_good lam N] with ω hω
  rintro ⟨hQ, t, ⟨ht0, htσ⟩, hcross⟩
  let k := rProc t ω - 1
  have hk : 1 ≤ k := by omega
  have hkt : rho k ω ≤ t := (K2.le_birthCount_iff hω ht0 k).mp le_rfl
  have hkN : k < N :=
    (K1.rho_strictMono hω.birth_pos).lt_iff_lt.mp (hkt.trans_lt (htσ.trans_lt hQ))
  have hs : t < sigma lam N k ω := by
    by_contra! h
    have := (K2.le_sbar_iff h0 hω ht0 hkN.le).mpr h
    omega
  have hc : rho k ω < sigma lam N k ω := hkt.trans_lt hs
  by_cases hfirst : k = 1
  · exact Or.inl (Or.inl (hfirst ▸ hc))
  by_cases hgap : 1 / Real.log N ≤ rho N ω - rho k ω
  · refine Or.inl (Or.inr ?_)
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hkN.le⟩, hc, hgap⟩
  · exact Or.inr ⟨sub_pos.mpr hQ, by linarith⟩

/-- Lemma 2.1: on the event that the final death precedes the final birth, the probability of a
crossing by the final death time tends to zero. -/
theorem lemma2_1_proof (lam : ℝ) (h0 : 0 < lam) :
    Tendsto (fun N => clockMeasure.real {ω | sigma lam N N ω < rho N ω ∧
      ∃ t ∈ Set.Icc 0 (sigma lam N N ω), sbar lam N t ω + 1 < rProc t ω}) atTop (𝓝 0) := by
  obtain ⟨C, -, hEarly⟩ := lemma3_1_proof lam h0
  have hFirst : Tendsto (fun N : ℕ => 1 / (1 + lam * (N : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using
      (tendsto_atTop_add_const_left _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop h0)).inv_tendsto_atTop
  have hSecond : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hInv := ((tendsto_pow_atTop (α := ℝ) (show (2 : ℕ) ≠ 0 by decide)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa only [Pi.inv_def, Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul hInv
  have hThird : Tendsto (fun N : ℕ => 1 / Real.log N) atTop (𝓝 0) := by
    simpa only [Pi.inv_def, Function.comp_def, one_div] using
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (hFirst.add hSecond).add hThird)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let F := A2.crossing lam N 1
  let H := earlyCrossingsFrom lam N 2
  let B : Set ClockSpace := {ω | 0 < rho N ω - sigma lam N N ω ∧
    rho N ω - sigma lam N N ω ≤ 1 / Real.log N}
  calc
    _ ≤ clockMeasure.real ((F ∪ H) ∪ B) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (crossing_subset_ae lam h0 N))
    _ ≤ (clockMeasure.real F + clockMeasure.real H) + clockMeasure.real B :=
      (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ _ := by
      rw [first_crossing_probability lam h0 N hN]
      refine add_le_add (add_le_add_right ?_ _) (Band.band_estimate lam h0 N ?_)
      · rw [← measureReal_congr (earlyCrossingsFrom_two_ae lam h0 N)]
        exact hEarly N hN
      · exact one_div_nonneg.mpr (Real.log_natCast_nonneg N)

end ChaseEscape.Est
