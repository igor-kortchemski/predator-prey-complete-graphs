module

public import ChaseEscape.Limit.Sandwich
public import ChaseEscape.Limit.Identify

/-! The survivor limits in Theorem 2. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ChaseEscape.Thm

private lemma hasLaw_common_X :
    HasLaw Cp.X (expOne : Measure ℝ) Cp.commonMeasure := by
  refine ⟨((measurable_pi_apply 0).comp measurable_snd).aemeasurable, ?_⟩
  change (Y3.P.prod Y3.P).map (fun ω : Cp.Space => ω.2 0) = expMeasure 1
  rw [show (fun ω : Cp.Space => ω.2 0) = (fun w : ℕ → ℝ => w 0) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_pi_apply 0) measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul,
    (Y3.hasLaw_kendallCoordinate 0).map_eq]


private lemma iIndep_common_coordinate :
    iIndepFun (fun i (ω : ℕ → ℝ) => ω i) Y3.P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  unfold Y3.P yuleMeasure
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

private lemma integral_exp_neg_coordinate (i : ℕ) :
    (∫ ω, Real.exp (-ω i) ∂Y3.P) = 1 / 2 := by
  convert (Exp.hasLaw_integral_exp (θ := -1) one_pos (by norm_num)
    (Y3.hasLaw_kendallCoordinate i)) using 1 <;> norm_num

private lemma integral_exp_neg_H (j : ℕ) :
    (∫ ω, Real.exp (-Y3.H j ω) ∂Y3.P) = 1 / 2 ^ (j + 1) := by
  have h := iIndep_common_coordinate.mgf_sum (t := -1)
    (fun i => measurable_pi_apply i) (Finset.range (j + 1))
  have hc (i : ℕ) : mgf (fun ω : ℕ → ℝ => ω i) Y3.P (-1) = 1 / 2 := by
    simpa only [mgf, neg_one_mul] using integral_exp_neg_coordinate i
  simp only [hc, Finset.prod_const, Finset.card_range] at h
  simpa only [mgf, neg_one_mul, Y3.H, Finset.sum_apply, one_div_pow] using h

private lemma commonMeasure_real_eq_integral_sections (A : Set Cp.Space)
    (hA : MeasurableSet A) :
    Cp.commonMeasure.real A = ∫ w, Y3.P.real {v | (w, v) ∈ A} ∂Y3.P := by
  rw [← integral_indicator_one hA]
  change (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂Y3.P.prod Y3.P) = _
  rw [integral_prod _ ((integrable_const 1).indicator hA)]
  congr 1
  funext w
  exact integral_indicator_one (hA.preimage
    (by fun_prop : Measurable fun v : ℕ → ℝ => (w, v)))

private lemma measurable_common_H_lt_X (j : ℕ) :
    MeasurableSet {ω | Cp.H j ω < Cp.X ω} := by
  change MeasurableSet {ω : Cp.Space | Y3.H j ω.1 < ω.2 0}
  exact measurableSet_lt ((Y3.measurable_H j).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)

private lemma commonMeasure_real_H_lt_X (j : ℕ) :
    Cp.commonMeasure.real {ω | Cp.H j ω < Cp.X ω} = 1 / 2 ^ (j + 1) := by
  let A : Set Cp.Space := {ω | Cp.H j ω < Cp.X ω}
  have hA : MeasurableSet A := measurable_common_H_lt_X j
  change Cp.commonMeasure.real A = _
  rw [commonMeasure_real_eq_integral_sections A hA]
  have hsec (w : ℕ → ℝ) : Y3.P.real {v | (w, v) ∈ A} =
      (expMeasure 1).real (Set.Ioi (Y3.H j w)) := by
    change Y3.P.real ((fun v : ℕ → ℝ => v 0) ⁻¹' Set.Ioi (Y3.H j w)) = _
    exact (Y3.hasLaw_kendallCoordinate 0).measureReal_eq measurableSet_Ioi
  calc
    (∫ w, Y3.P.real {v | (w, v) ∈ A} ∂Y3.P) =
        ∫ w, Real.exp (-Y3.H j w) ∂Y3.P := by
      apply integral_congr_ae
      filter_upwards [Y3.ae_pos] with w hw
      have hH : 0 ≤ Y3.H j w := by
        unfold Y3.H
        exact Finset.sum_nonneg fun i _ => (hw i).le
      rw [hsec, Exp.expMeasure_real_Ioi one_pos hH, neg_one_mul]
    _ = 1 / 2 ^ (j + 1) := integral_exp_neg_H j

private lemma ae_common_H_strictMono_tendsto :
    ∀ᵐ ω ∂Cp.commonMeasure, StrictMono (fun j => Cp.H j ω) ∧
      Tendsto (fun j => Cp.H j ω) atTop atTop := by
  have hp : ∀ᵐ ω ∂Cp.commonMeasure, ∀ i, 0 < ω.1 i :=
    (measurePreserving_fst (μ := Y3.P) (ν := Y3.P)).quasiMeasurePreserving.ae Y3.ae_pos
  filter_upwards [hp, Cp.ae_HG_div] with ω hp hd
  refine ⟨strictMono_nat_of_lt_succ fun j => ?_, ?_⟩
  · change Y3.H j ω.1 < Y3.H (j + 1) ω.1
    rw [Y3.H_succ]
    linarith [hp (j + 1)]
  · apply (hd.1.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact div_mul_cancel₀ _ (by exact_mod_cast hN.ne')

private lemma ae_criticalCount_zero :
    {ω | Dn.criticalCount ω = 0} =ᵐ[Cp.commonMeasure]
      {ω | ¬Cp.H 0 ω < Cp.X ω} := by
  filter_upwards [ae_common_H_strictMono_tendsto] with ω hω
  obtain ⟨hm, hH⟩ := hω
  let hex : ∃ j, Cp.X ω ≤ Cp.H j ω :=
    (hH.eventually (eventually_ge_atTop (Cp.X ω))).exists
  let k := Nat.find hex
  have hset : {j | Cp.H j ω < Cp.X ω} = Set.Iio k := by
    ext j
    constructor
    · intro hj
      by_contra hjk
      exact (not_le_of_gt hj) ((Nat.find_spec hex).trans (hm.monotone (Nat.le_of_not_gt hjk)))
    · intro hj
      exact lt_of_not_ge (Nat.find_min hex hj)
  have hc : Dn.criticalCount ω = k := by
    change {j | Cp.H j ω < Cp.X ω}.ncard = k
    rw [hset, Set.ncard_Iio_nat]
  apply propext
  rw [hc]
  constructor
  · intro hk
    have hspec := Nat.find_spec hex
    change Cp.X ω ≤ Cp.H k ω at hspec
    rw [hk] at hspec
    exact not_lt_of_ge hspec
  · intro h0
    by_contra hk
    have hmin := Nat.find_min hex (m := 0) (Nat.pos_of_ne_zero hk)
    exact h0 (lt_of_not_ge hmin)

private lemma ae_criticalCount_succ (i : ℕ) :
    {ω | Dn.criticalCount ω = i + 1} =ᵐ[Cp.commonMeasure]
      {ω | Cp.H i ω < Cp.X ω ∧ ¬Cp.H (i + 1) ω < Cp.X ω} := by
  filter_upwards [ae_common_H_strictMono_tendsto] with ω hω
  obtain ⟨hm, hH⟩ := hω
  let hex : ∃ j, Cp.X ω ≤ Cp.H j ω :=
    (hH.eventually (eventually_ge_atTop (Cp.X ω))).exists
  let k := Nat.find hex
  have hset : {j | Cp.H j ω < Cp.X ω} = Set.Iio k := by
    ext j
    constructor
    · intro hj
      by_contra hjk
      exact (not_le_of_gt hj) ((Nat.find_spec hex).trans (hm.monotone (Nat.le_of_not_gt hjk)))
    · intro hj
      exact lt_of_not_ge (Nat.find_min hex hj)
  have hc : Dn.criticalCount ω = k := by
    change {j | Cp.H j ω < Cp.X ω}.ncard = k
    rw [hset, Set.ncard_Iio_nat]
  apply propext
  rw [hc]
  constructor
  · intro hk
    have hik : i < k := by omega
    refine ⟨lt_of_not_ge (Nat.find_min hex hik), ?_⟩
    have hspec := Nat.find_spec hex
    change Cp.X ω ≤ Cp.H k ω at hspec
    rw [hk] at hspec
    exact not_lt_of_ge hspec
  · rintro ⟨hi, hi1⟩
    apply le_antisymm
    · exact Nat.find_le (le_of_not_gt hi1)
    · by_contra! hki
      exact (not_lt_of_ge ((Nat.find_spec hex).trans
        (hm.monotone (Nat.le_of_lt_succ hki)))) hi

private lemma commonMeasure_real_criticalCount (i : ℕ) :
    Cp.commonMeasure.real {ω | Dn.criticalCount ω = i} = 1 / 2 ^ (i + 1) := by
  cases i with
  | zero =>
      have hcomp : {ω | ¬Cp.H 0 ω < Cp.X ω} = {ω | Cp.H 0 ω < Cp.X ω}ᶜ := by
        ext ω
        rfl
      rw [measureReal_congr ae_criticalCount_zero, hcomp,
        measureReal_compl (measurable_common_H_lt_X 0), probReal_univ,
        commonMeasure_real_H_lt_X]
      norm_num
  | succ i =>
      have heq : {ω | Dn.criticalCount ω = i + 1} =ᵐ[Cp.commonMeasure]
          {ω | Cp.H i ω < Cp.X ω} \ {ω | Cp.H (i + 1) ω < Cp.X ω} := by
        filter_upwards [ae_criticalCount_succ i] with ω hω
        exact hω
      rw [measureReal_congr heq, measureReal_sdiff' (measurable_common_H_lt_X (i + 1))]
      have hu : {ω | Cp.H i ω < Cp.X ω} ∪ {ω | Cp.H (i + 1) ω < Cp.X ω} =ᵐ[Cp.commonMeasure]
          {ω | Cp.H i ω < Cp.X ω} := by
        filter_upwards [ae_common_H_strictMono_tendsto] with ω hω
        apply propext
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun h => h.elim id (fun hnext =>
          (hω.1.monotone (Nat.le_succ i)).trans_lt hnext), Or.inl⟩
      rw [measureReal_congr hu, commonMeasure_real_H_lt_X, commonMeasure_real_H_lt_X]
      field_simp [pow_succ]; ring

/-- Theorem 2 (i), `λ ∈ (0, 1)`: `S^(N) / N^{1-λ} → Exp(1)^λ` in distribution. -/
theorem theorem2_i_proof (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    ConvInDist (fun N => lawOf lam N fun x => (S x : ℝ) / (N : ℝ) ^ (1 - lam))
      (powExpLaw lam) := by
  have hmap : ProbabilityMeasure.map
      (⟨Cp.commonMeasure, inferInstance⟩ : ProbabilityMeasure Cp.Space)
      (fun ω => Cp.X ω ^ lam) = powExpLaw lam :=
    ProbabilityMeasure.toMeasure_injective (Identify.hasLaw_rpow hasLaw_common_X lam).map_eq
  rw [← hmap]
  exact Dn.theorem2_i_commonLaw lam h0 h1

/-- Theorem 2 (ii), `λ = 1`: the critical point masses converge to `1 / 2^(i+1)`. -/
theorem theorem2_ii_proof (i : ℕ) :
    Tendsto (fun N => prob 1 N {x | S x = i}) atTop (𝓝 (1 / 2 ^ (i + 1))) := by
  rw [← commonMeasure_real_criticalCount i]
  exact Dn.theorem2_ii_commonMass i

end ChaseEscape.Thm
