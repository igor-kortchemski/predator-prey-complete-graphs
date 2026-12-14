module

public import ChaseEscape.Thm.T5Aux
public import ChaseEscape.Thm.T2
public import ChaseEscape.Limit.Identify
public import ChaseEscape.Prob.LawLpTransfer
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.PSeries

/-! The critical and supercritical survivor moments in Theorem 5. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Asymptotics

namespace ChaseEscape.Thm.T5b

open Em

private theorem abs_natCast (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)

private theorem measurable_crossing (lam : ℝ) (N k : ℕ) :
    MeasurableSet (A2.crossing lam N k) :=
  measurableSet_lt (K1.measurable_rho k) (K1.measurable_sigma lam N k)

private theorem measurable_earlyCrossings (lam : ℝ) (N : ℕ) :
    MeasurableSet (Est.earlyCrossingsFrom lam N 2) := by
  unfold Est.earlyCrossingsFrom A2.earlyCrossing
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    (measurable_crossing lam N k).inter
      (measurableSet_le measurable_const ((K1.measurable_rho N).sub (K1.measurable_rho k)))

private theorem measurable_finalState (lam : ℝ) (N : ℕ) :
    Measurable (mergeFinal lam N ∘ Cp.toClock lam) :=
  (K1.measurable_mergeFinal lam N).comp (Cp.measurable_toClock lam)

private theorem measurable_survivor (lam : ℝ) (N : ℕ) : Measurable (Dn.survivor lam N) :=
  (measurable_of_countable S).comp (measurable_finalState lam N)

private theorem measurable_good (lam : ℝ) (N : ℕ) : Measurable (goodSurvivor lam N) :=
  (measurable_survivor lam N).indicator
    (((measurable_crossing lam N 1).preimage (Cp.measurable_toClock lam)).union
      ((measurable_earlyCrossings lam N).preimage (Cp.measurable_toClock lam))).compl

private theorem survivor_eq_on_firstBad {lam : ℝ} {N : ℕ} (hN : 1 ≤ N) {ω : Cp.Space}
    (hω : ω ∈ Dn.firstBad lam N) : Dn.survivor lam N ω = N := by
  let w := Cp.toClock lam ω
  have hc : rho 1 w < sigma lam N 1 w := hω
  have hstep : K2.augmentedPath lam N 1 w = ((N, 0, 2), 0, 1) := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, K2.augmentedPath_succ]
    change mergeStep lam N w ((N, 1, 1), 0, 0) = _
    simp [mergeStep, show N ≠ 0 by omega, hc.not_gt]
  have habs : K2.Absorbed (mergePath lam N 1 w) := by
    rw [← K2.augmentedPath_state, hstep]
    exact Or.inr rfl
  change S (mergePath lam N (2 * N) w) = N
  rw [← K2.augmentedPath_state, K2.augmentedPath_eq_of_absorbed (by omega) habs, hstep]
  rfl

private theorem ae_earlyBad_absent {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, ∀ᶠ N in atTop, ω ∉ Dn.earlyBad lam N := by
  obtain ⟨C, hC, hbound⟩ := Est.lemma3_1_proof lam h0
  have hs : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left C
  have hb (n : ℕ) : Cp.commonMeasure (Dn.earlyBad lam (n + 1)) ≤
      ENNReal.ofReal (C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [Dn.earlyBad, Cp.measure_clockEvent h0 (measurable_earlyCrossings lam _),
      ← ofReal_measureReal (μ := clockMeasure)]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_congr (Est.earlyCrossingsFrom_two_ae lam h0 (n + 1)), mul_one_div]
    exact hbound _ (Nat.succ_pos n)
  have he := ae_eventually_notMem
    (ne_top_of_le_ne_top (((summable_nat_add_iff 1).mpr hs).tsum_ofReal_lt_top).ne
      (ENNReal.tsum_le_tsum hb))
  filter_upwards [he] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨M + 1, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact hM n (by omega)

private theorem scale_eq_one {lam : ℝ} (h1 : 1 ≤ lam) {N : ℕ} (hN : 1 ≤ N) :
    scale lam N = 1 := by
  apply max_eq_left
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (sub_nonpos.mpr h1)

private theorem good_moment_bound {lam : ℝ} (h1 : 1 ≤ lam) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ N : ℕ,
      Integrable (fun ω => (goodSurvivor lam N ω : ℝ) ^ p) Cp.commonMeasure ∧
      (∫ ω, (goodSurvivor lam N ω : ℝ) ^ p ∂Cp.commonMeasure) ≤ C := by
  obtain ⟨C, hC⟩ := uniform_W_moments (zero_lt_one.trans_le h1) hp
  refine ⟨C, fun N => ?_⟩
  have hscale : scale lam N = 1 := by
    by_cases hN : 1 ≤ N
    · exact scale_eq_one h1 hN
    · have : N = 0 := by omega
      subst N
      simp only [scale, Dn.dN, Nat.cast_zero]
      exact max_eq_left (Real.zero_rpow_le_one _)
  have hbound : ∀ᵐ ω ∂Cp.commonMeasure,
      (goodSurvivor lam N ω : ℝ) ^ p ≤ (Dn.W lam N (Dn.hN N) ω : ℝ) ^ p := by
    filter_upwards [ae_goodSurvivor_le_W (zero_lt_one.trans_le h1)] with ω hω
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hω N)) hp.le
  have hWi : Integrable (fun ω => (Dn.W lam N (Dn.hN N) ω : ℝ) ^ p) Cp.commonMeasure := by
    simpa only [hscale, div_one] using (hC N).1
  have hWi_bound : (∫ ω, (Dn.W lam N (Dn.hN N) ω : ℝ) ^ p ∂Cp.commonMeasure) ≤ C := by
    simpa only [hscale, div_one] using (hC N).2
  have hgi : Integrable (fun ω => (goodSurvivor lam N ω : ℝ) ^ p) Cp.commonMeasure := by
    apply hWi.mono'
      (((measurable_of_countable (fun n : ℕ => (n : ℝ) ^ p)).comp
        (measurable_good lam N)).aestronglyMeasurable)
    filter_upwards [hbound] with ω hω
    change |(goodSurvivor lam N ω : ℝ) ^ p| ≤ _
    rwa [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact ⟨hgi, (integral_mono_ae hgi hWi hbound).trans hWi_bound⟩


private theorem ae_good_critical :
    ∀ᵐ ω ∂Cp.commonMeasure,
      Tendsto (fun N => (goodSurvivor 1 N ω : ℝ)) atTop (𝓝 (Dn.criticalCount ω : ℝ)) := by
  filter_upwards [Dn.ae_survivor_critical, ae_earlyBad_absent one_pos] with ω hs hb
  apply tendsto_const_nhds.congr'
  filter_upwards [hs, hb, eventually_gt_atTop (Dn.criticalCount ω)] with N hs hb hN
  have hf : ω ∉ Dn.firstBad 1 N := by
    intro hf
    rw [survivor_eq_on_firstBad (by omega) hf] at hs
    omega
  rw [goodSurvivor, Set.indicator_of_mem (show ω ∈ (Dn.firstBad 1 N ∪ Dn.earlyBad 1 N)ᶜ
    from fun h => h.elim hf hb), hs]

private theorem ae_good_supercritical {lam : ℝ} (h1 : 1 < lam) :
    ∀ᵐ ω ∂Cp.commonMeasure, Tendsto (fun N => (goodSurvivor lam N ω : ℝ)) atTop (𝓝 0) := by
  filter_upwards [Dn.ae_survivor_supercritical h1,
    ae_earlyBad_absent (zero_lt_one.trans h1)] with ω hs hb
  apply tendsto_const_nhds.congr'
  filter_upwards [hs, hb, eventually_ge_atTop (1 : ℕ)] with N hs hb hN
  have hf : ω ∉ Dn.firstBad lam N := by
    intro hf
    rw [survivor_eq_on_firstBad hN hf] at hs
    omega
  rw [goodSurvivor, Set.indicator_of_mem (show ω ∈ (Dn.firstBad lam N ∪ Dn.earlyBad lam N)ᶜ
    from fun h => h.elim hf hb), hs, Nat.cast_zero]

private theorem criticalCount_masses (i : ℕ) :
    Cp.commonMeasure.real {ω | Dn.criticalCount ω = i} = 1 / 2 ^ (i + 1) :=
  tendsto_nhds_unique (Dn.theorem2_ii_commonMass i) ( theorem2_ii_proof i)

private theorem map_criticalCount :
    Cp.commonMeasure.map Dn.criticalCount = (Identify.criticalGeometricMeasure : Measure ℕ) := by
  apply Measure.ext_of_measureReal_singleton
  intro i
  rw [map_measureReal_apply Dn.measurable_criticalCount (MeasurableSet.singleton i)]
  exact (criticalCount_masses i).trans (Identify.criticalGeometricMeasure_real_singleton i).symm

private theorem integrable_critical_second :
    Integrable (fun ω => |(Dn.criticalCount ω : ℝ)| ^ (2 : ℝ)) Cp.commonMeasure := by
  have hp : Identify.criticalGeometricParameter ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [Identify.criticalGeometricParameter] at hv
  have hs : Summable (fun n : ℕ =>
      (1 - (Identify.criticalGeometricParameter : ℝ)) ^ n *
        (Identify.criticalGeometricParameter : ℝ) * ‖|(n : ℝ)| ^ (2 : ℝ)‖) := by
    have h := (summable_norm_pow_mul_geometric_of_norm_lt_one 2
      (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2 : ℝ)
    refine h.congr fun n => ?_
    norm_num [Identify.criticalGeometricParameter, Real.rpow_two, norm_mul, norm_pow]
    ring
  have hg : Integrable (fun n : ℕ => |(n : ℝ)| ^ (2 : ℝ))
      (Identify.criticalGeometricMeasure : Measure ℕ) := by
    exact integrable_geometricMeasure_iff hp |>.2 hs
  have hm : Integrable (fun n : ℕ => |(n : ℝ)| ^ (2 : ℝ))
      (Cp.commonMeasure.map Dn.criticalCount) := by
    rwa [map_criticalCount]
  exact (integrable_map_measure (by fun_prop) Dn.measurable_criticalCount.aemeasurable).1 hm

private theorem integral_criticalCount :
    (∫ ω, (Dn.criticalCount ω : ℝ) ∂Cp.commonMeasure) = 1 := by
  rw [← integral_map Dn.measurable_criticalCount.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun n : ℕ => (n : ℝ))
      (Cp.commonMeasure.map Dn.criticalCount)), map_criticalCount]
  change (∫ n : ℕ, (n : ℝ) ∂geometricMeasure Identify.criticalGeometricParameter) = 1
  have hp : Identify.criticalGeometricParameter ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num [Identify.criticalGeometricParameter] at hv
  rw [integral_geometricMeasure hp]
  have ht := tsum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  calc
    _ = (∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) := by
      rw [← tsum_mul_right]
      congr 1 with n
      norm_num [Identify.criticalGeometricParameter, smul_eq_mul]
      ring
    _ = 1 := by rw [ht]; norm_num


private theorem good_mean_critical :
    Tendsto (fun N => ∫ ω, (goodSurvivor 1 N ω : ℝ) ∂Cp.commonMeasure) atTop (𝓝 1) := by
  let P : ProbabilityMeasure Cp.Space := ⟨Cp.commonMeasure, inferInstance⟩
  let Y : ℕ → Cp.Space → ℝ := fun N ω => (goodSurvivor 1 N ω : ℝ)
  let Z : Cp.Space → ℝ := fun ω => (Dn.criticalCount ω : ℝ)
  let μs : ℕ → ProbabilityMeasure ℝ := fun N => P.map (Y N)
  let μ : ProbabilityMeasure ℝ := P.map Z
  have hY (N : ℕ) : AEMeasurable (Y N) P :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_good 1 N)).aemeasurable
  have hZ : AEMeasurable Z P :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp Dn.measurable_criticalCount).aemeasurable
  obtain ⟨C, hC⟩ := good_moment_bound (lam := 1) le_rfl (p := 2) (by norm_num)
  have hYr (N : ℕ) : Integrable (fun ω => |Y N ω| ^ (2 : ℝ)) P := by
    change Integrable (fun ω => |Y N ω| ^ (2 : ℝ)) Cp.commonMeasure
    simpa only [Y, abs_natCast] using (hC N).1
  have hbound : ∃ B : ℝ, ∀ N, ∫ ω, |Y N ω| ^ (2 : ℝ) ∂P ≤ B := by
    refine ⟨C, fun N => ?_⟩
    change (∫ ω, |Y N ω| ^ (2 : ℝ) ∂Cp.commonMeasure) ≤ C
    simpa only [Y, abs_natCast] using (hC N).2
  have hZr : Integrable (fun ω => |Z ω| ^ (2 : ℝ)) P := by
    change Integrable (fun ω => |Z ω| ^ (2 : ℝ)) Cp.commonMeasure
    simpa only [Z] using integrable_critical_second
  have hLp : ConvInLp 1 μs μ := convInLp_of_tendsto_ae (P := P) (Y := Y) (Z := Z) (μs := μs) (μ := μ) one_pos one_lt_two hY hZ
    (fun N => (ProbabilityMeasure.toMeasure_map P).symm) (ProbabilityMeasure.toMeasure_map P).symm
    hYr hbound hZr ae_good_critical
  have ht := hLp.2.2.2
  have hmapY (N : ℕ) : (∫ x, |x| ^ (1 : ℝ) ∂(μs N : Measure ℝ)) =
      ∫ ω, |Y N ω| ^ (1 : ℝ) ∂P := by
    change (∫ x, |x| ^ (1 : ℝ) ∂Measure.map (Y N) (P : Measure Cp.Space)) = _
    rw [integral_map (hY N) (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => |x| ^ (1 : ℝ)) (Measure.map (Y N) (P : Measure Cp.Space)))]
  have hmapZ : (∫ x, |x| ^ (1 : ℝ) ∂(μ : Measure ℝ)) =
      ∫ ω, |Z ω| ^ (1 : ℝ) ∂P := by
    change (∫ x, |x| ^ (1 : ℝ) ∂Measure.map Z (P : Measure Cp.Space)) = _
    rw [integral_map hZ (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => |x| ^ (1 : ℝ)) (Measure.map Z (P : Measure Cp.Space)))]
  simp_rw [hmapY] at ht
  rw [hmapZ] at ht
  simp only [Y, Z, abs_natCast, Real.rpow_one] at ht
  change Tendsto (fun N => ∫ ω, (goodSurvivor 1 N ω : ℝ) ∂Cp.commonMeasure) atTop
    (𝓝 (∫ ω, (Dn.criticalCount ω : ℝ) ∂Cp.commonMeasure)) at ht
  rwa [integral_criticalCount] at ht

private theorem good_mean_supercritical {lam : ℝ} (h1 : 1 < lam) :
    Tendsto (fun N => ∫ ω, (goodSurvivor lam N ω : ℝ) ∂Cp.commonMeasure) atTop (𝓝 0) := by
  let P : ProbabilityMeasure Cp.Space := ⟨Cp.commonMeasure, inferInstance⟩
  let Y : ℕ → Cp.Space → ℝ := fun N ω => (goodSurvivor lam N ω : ℝ)
  let Z : Cp.Space → ℝ := fun _ => 0
  let μs : ℕ → ProbabilityMeasure ℝ := fun N => P.map (Y N)
  let μ : ProbabilityMeasure ℝ := P.map Z
  have hY (N : ℕ) : AEMeasurable (Y N) P :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_good lam N)).aemeasurable
  have hZ : AEMeasurable Z P := aemeasurable_const
  obtain ⟨C, hC⟩ := good_moment_bound h1.le (p := 2) (by norm_num)
  have hYr (N : ℕ) : Integrable (fun ω => |Y N ω| ^ (2 : ℝ)) P := by
    change Integrable (fun ω => |Y N ω| ^ (2 : ℝ)) Cp.commonMeasure
    simpa only [Y, abs_natCast] using (hC N).1
  have hbound : ∃ B : ℝ, ∀ N, ∫ ω, |Y N ω| ^ (2 : ℝ) ∂P ≤ B := by
    refine ⟨C, fun N => ?_⟩
    change (∫ ω, |Y N ω| ^ (2 : ℝ) ∂Cp.commonMeasure) ≤ C
    simpa only [Y, abs_natCast] using (hC N).2
  have hZr : Integrable (fun ω => |Z ω| ^ (2 : ℝ)) P := by
    change Integrable (fun ω => |Z ω| ^ (2 : ℝ)) Cp.commonMeasure
    simp [Z]
  have hLp : ConvInLp 1 μs μ := convInLp_of_tendsto_ae (P := P) (Y := Y) (Z := Z) (μs := μs) (μ := μ) one_pos one_lt_two hY hZ
    (fun N => (ProbabilityMeasure.toMeasure_map P).symm) (ProbabilityMeasure.toMeasure_map P).symm
    hYr hbound hZr (ae_good_supercritical h1)
  have ht := hLp.2.2.2
  have hmapY (N : ℕ) : (∫ x, |x| ^ (1 : ℝ) ∂(μs N : Measure ℝ)) =
      ∫ ω, |Y N ω| ^ (1 : ℝ) ∂P := by
    change (∫ x, |x| ^ (1 : ℝ) ∂Measure.map (Y N) (P : Measure Cp.Space)) = _
    rw [integral_map (hY N) (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => |x| ^ (1 : ℝ)) (Measure.map (Y N) (P : Measure Cp.Space)))]
  have hmapZ : (∫ x, |x| ^ (1 : ℝ) ∂(μ : Measure ℝ)) =
      ∫ ω, |Z ω| ^ (1 : ℝ) ∂P := by
    change (∫ x, |x| ^ (1 : ℝ) ∂Measure.map Z (P : Measure Cp.Space)) = _
    rw [integral_map hZ (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => |x| ^ (1 : ℝ)) (Measure.map Z (P : Measure Cp.Space)))]
  simp_rw [hmapY] at ht
  rw [hmapZ] at ht
  simp only [Y, Z, abs_natCast, Real.rpow_one, integral_zero,
    abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) ≠ 0)] at ht
  change Tendsto (fun N => ∫ ω, (goodSurvivor lam N ω : ℝ) ∂Cp.commonMeasure) atTop (𝓝 0) at ht
  exact ht


private theorem first_mean_tendsto {lam : ℝ} (h0 : 0 < lam) :
    Tendsto (fun N : ℕ => (N : ℝ) / (1 + lam * N)) atTop (𝓝 (1 / lam)) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun N : ℕ => (lam + (N : ℝ)⁻¹)⁻¹) atTop (𝓝 (1 / lam)) := by
    simpa only [add_zero, one_div] using
      (tendsto_const_nhds.add hi).inv₀ (by simpa only [add_zero] using h0.ne')
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 1 + lam * N ≠ 0 := by positivity
  have hd' : lam + (N : ℝ)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

private theorem mean_of_good_limit {lam L : ℝ} (h0 : 0 < lam)
    (hg : Tendsto (fun N => ∫ ω, (goodSurvivor lam N ω : ℝ) ∂Cp.commonMeasure) atTop (𝓝 L)) :
    Tendsto (fun N => expect lam N fun x => (S x : ℝ)) atTop (𝓝 (1 / lam + L)) := by
  let M := fun N => expect lam N fun x => (S x : ℝ)
  let A := fun N : ℕ => (N : ℝ) / (1 + lam * N)
  let G := fun N => ∫ ω, (goodSurvivor lam N ω : ℝ) ∂Cp.commonMeasure
  let E := fun N => M N - A N - G N
  obtain ⟨C, hC, hdec⟩ := moment_decomposition h0
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => C * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hi.const_mul C
  have hE0 : ∀ᶠ N in atTop, 0 ≤ E N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨ε, hε, hbε, hd⟩ := hdec N hN 1 one_pos
    simp only [Real.rpow_one] at hd
    have hE : E N = ε := by dsimp [E, M, A, G]; rw [hd]; ring
    rw [hE]
    exact hε
  have hEb : ∀ᶠ N in atTop, E N ≤ C * (N : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨ε, hε, hbε, hd⟩ := hdec N hN 1 one_pos
    simp only [Real.rpow_one] at hd
    have hE : E N = ε := by dsimp [E, M, A, G]; rw [hd]; ring
    rw [hE]
    simpa only [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using hbε
  have hEt : Tendsto E atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb hE0 hEb
  have ht := ((first_mean_tendsto h0).add hg).add hEt
  have ht' : Tendsto (fun N => A N + G N + E N) atTop (𝓝 (1 / lam + L)) := by
    simpa using ht
  apply ht'.congr'
  exact Eventually.of_forall fun N => by dsimp [E]; ring


private theorem first_ratio_tendsto {lam : ℝ} (h0 : 0 < lam) (p : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ p / (1 + lam * N)) /
      ((N : ℝ) ^ (p - 1) / lam)) atTop (𝓝 1) := by
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun N : ℕ => lam + (N : ℝ)⁻¹) atTop (𝓝 lam) := by
    simpa using tendsto_const_nhds.add hi
  have hnum : Tendsto (fun _ : ℕ => lam) atTop (𝓝 lam) := tendsto_const_nhds
  have ht : Tendsto (fun N : ℕ => lam / (lam + (N : ℝ)⁻¹)) atTop (𝓝 1) := by
    convert hnum.div hden h0.ne' using 1
    simp [h0.ne']
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < (N : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn _
  have hd : 1 + lam * N ≠ 0 := by positivity
  have hd' : lam + (N : ℝ)⁻¹ ≠ 0 := by positivity
  have hpow : (N : ℝ) ^ p = (N : ℝ) ^ (p - 1) * N := by
    calc
      _ = (N : ℝ) ^ ((p - 1) + 1) := by congr 1; ring
      _ = (N : ℝ) ^ (p - 1) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hn _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hpow]
  field_simp
  ring

private theorem moment_large {lam : ℝ} (h0 : 0 < lam) (h1 : 1 ≤ lam) {p : ℝ}
    (hp : 1 < p) :
    (fun N => expect lam N fun x => (S x : ℝ) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p - 1) / lam := by
  have he : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (p - 1) / lam ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact div_ne_zero (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).ne' h0.ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one he).2
  let T := fun N : ℕ => (N : ℝ) ^ (p - 1) / lam
  let M := fun N => (expect lam N fun x => (S x : ℝ) ^ p) / T N
  let F := fun N : ℕ => ((N : ℝ) ^ p / (1 + lam * N)) / T N
  let G := fun N => (∫ ω, (goodSurvivor lam N ω : ℝ) ^ p ∂Cp.commonMeasure) / T N
  let E := fun N => M N - F N - G N
  obtain ⟨C, hC, hdec⟩ := moment_decomposition h0
  obtain ⟨Cg, hg⟩ := good_moment_bound h1 (zero_lt_one.trans hp)
  have hr : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, show 1 - p = -(p - 1) by ring] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  have hbG : Tendsto (fun N : ℕ => Cg * lam * (N : ℝ) ^ (1 - p)) atTop (𝓝 0) := by
    simpa using hr.const_mul (Cg * lam)
  have hG0 : ∀ᶠ N in atTop, 0 ≤ G N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by dsimp [T]; positivity)
  have hGb : ∀ᶠ N in atTop, G N ≤ Cg * lam * (N : ℝ) ^ (1 - p) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hnp : (0 : ℝ) < (N : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn _
    have hT : 0 < T N := div_pos hnp h0
    calc
      G N ≤ Cg / T N := div_le_div_of_nonneg_right (hg N).2 hT.le
      _ = Cg * lam * (N : ℝ) ^ (1 - p) := by
        dsimp [T]
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hn.le]
        field_simp
  have hGt : Tendsto G atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbG hG0 hGb
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbE : Tendsto (fun N : ℕ => C * lam * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using hi.const_mul (C * lam)
  have hE0 : ∀ᶠ N in atTop, 0 ≤ E N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨ε, hε, hbε, hd⟩ := hdec N hN p (zero_lt_one.trans hp)
    have hE : E N = ε / T N := by dsimp [E, M, F, G]; rw [hd]; ring
    rw [hE]
    exact div_nonneg hε (by dsimp [T]; positivity)
  have hEb : ∀ᶠ N in atTop, E N ≤ C * lam * (N : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    obtain ⟨ε, hε, hbε, hd⟩ := hdec N hN p (zero_lt_one.trans hp)
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hnp : (0 : ℝ) < (N : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hn _
    have hE : E N = ε / T N := by dsimp [E, M, F, G]; rw [hd]; ring
    rw [hE]
    calc
      ε / T N ≤ (C * (N : ℝ) ^ (p - 2)) / T N := by
        exact div_le_div_of_nonneg_right hbε (by dsimp [T]; positivity)
      _ = C * lam * (N : ℝ)⁻¹ := by
        dsimp [T]
        have hpow : (N : ℝ) ^ (p - 1) = (N : ℝ) ^ (p - 2) * N := by
          calc
            _ = (N : ℝ) ^ ((p - 2) + 1) := by congr 1; ring
            _ = (N : ℝ) ^ (p - 2) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hn _ _
            _ = _ := by rw [Real.rpow_one]
        rw [hpow]
        field_simp
  have hEt : Tendsto E atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbE hE0 hEb
  have ht := ((first_ratio_tendsto h0 p).add hGt).add hEt
  have ht' : Tendsto (fun N => F N + G N + E N) atTop (𝓝 1) := by
    simpa using ht
  apply ht'.congr'
  exact Eventually.of_forall fun N => by dsimp [E]; ring

end ChaseEscape.Thm.T5b


namespace ChaseEscape.Thm

/-- Theorem 5 (ii): the critical survivor mean tends to `2`. -/
theorem theorem5_ii_mean_proof :
    Tendsto (fun N => expect 1 N fun x => (S x : ℝ)) atTop (𝓝 2) := by
  convert T5b.mean_of_good_limit one_pos T5b.good_mean_critical using 1
  norm_num

/-- Theorem 5 (ii): critical survivor moments of order `p > 1` grow like `N^(p-1)`. -/
theorem theorem5_ii_moment_proof (p : ℝ) (hp : 1 < p) :
    (fun N => expect 1 N fun x => (S x : ℝ) ^ p) ~[atTop] fun N => (N : ℝ) ^ (p - 1) := by
  simpa using T5b.moment_large one_pos le_rfl hp

/-- Theorem 5 (iii): the supercritical survivor mean tends to `1 / lam`. -/
theorem theorem5_iii_mean_proof (lam : ℝ) (h1 : 1 < lam) :
    Tendsto (fun N => expect lam N fun x => (S x : ℝ)) atTop (𝓝 (1 / lam)) := by
  simpa using T5b.mean_of_good_limit (zero_lt_one.trans h1) (T5b.good_mean_supercritical h1)

/-- Theorem 5 (iii): supercritical survivor moments grow like `N^(p-1) / lam`. -/
theorem theorem5_iii_moment_proof (lam : ℝ) (h1 : 1 < lam) (p : ℝ) (hp : 1 ≤ p) :
    (fun N => expect lam N fun x => (S x : ℝ) ^ p) ~[atTop]
      fun N => (N : ℝ) ^ (p - 1) / lam := by
  rcases hp.eq_or_lt with rfl | hp
  · have h0 : 0 < lam := zero_lt_one.trans h1
    have he : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 : ℝ) - 1) / lam ≠ 0 := by
      exact Eventually.of_forall fun N => by simp [h0.ne']
    apply (Asymptotics.isEquivalent_iff_tendsto_one he).2
    simp only [Real.rpow_one, sub_self, Real.rpow_zero]
    change Tendsto (fun N => (expect lam N fun x => (S x : ℝ)) / (1 / lam)) atTop (𝓝 1)
    simpa [h0.ne'] using (theorem5_iii_mean_proof lam h1).div_const (1 / lam)
  · exact T5b.moment_large (zero_lt_one.trans h1) h1.le hp

end ChaseEscape.Thm
