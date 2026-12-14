module

public import ChaseEscape.Prob.WeakWrappers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Transfer of almost-sure convergence to convergence of absolute moments

A bounded moment of order `r > p` gives uniform integrability of the `p`-th absolute
moments.  Vitali's theorem then transfers convergence in probability (and hence almost-sure
convergence) to convergence of those moments and to the law-level predicate `ConvInLp`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ChaseEscape.LawLpTransfer

/-- A uniform `q`-moment bound with `q > 1` implies uniform integrability in `L¹`. -/
private theorem unifIntegrable_one_of_moment_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ι → Ω → ℝ} {q B : ℝ}
    (hq : 1 < q) (hf : ∀ i, AEMeasurable (f i) P)
    (hint : ∀ i, Integrable (fun ω => ‖f i ω‖ ^ q) P)
    (hbound : ∀ i, ∫ ω, ‖f i ω‖ ^ q ∂P ≤ B) : UnifIntegrable f 1 P := by
  have hfq (i : ι) : MemLp (f i) (ENNReal.ofReal q) P := by
    apply (integrable_norm_rpow_iff (hf i).aestronglyMeasurable (by positivity) (by simp)).1
    simpa only [ENNReal.toReal_ofReal (le_trans zero_le_one hq.le)] using hint i
  have hf1 (i : ι) : MemLp (f i) 1 P := by
    apply (hfq i).mono_exponent
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  refine (uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun i => (hf1 i).aestronglyMeasurable) ?_).1
  intro ε hε
  by_cases hεtop : ε = ∞
  · exact ⟨0, fun i => by simp [hεtop]⟩
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hpow : Tendsto (fun C : ℝ => C ^ (1 - q)) atTop (𝓝 0) := by
    have he : 1 - q = -(q - 1) := by ring
    rw [he]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have hlim : Tendsto (fun C : ℝ => C ^ (1 - q) * B) atTop (𝓝 0) := by
    simpa using hpow.mul_const B
  have hev : ∀ᶠ C : ℝ in atTop, C ^ (1 - q) * B < ε.toReal :=
    (tendsto_order.1 hlim).2 _ hεreal
  obtain ⟨C, hC, hCε⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  refine ⟨C.toNNReal, fun i => ?_⟩
  let s : Set Ω := {ω | C.toNNReal ≤ ‖f i ω‖₊}
  have hs : NullMeasurableSet s P := by
    exact nullMeasurableSet_le aemeasurable_const (hf i).nnnorm
  have htail : MemLp (s.indicator (f i)) 1 P := (hf1 i).indicator hs
  change eLpNorm (s.indicator (f i)) 1 P ≤ ε
  rw [htail.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
  rw [← ENNReal.ofReal_toReal hεtop]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans ?_ hCε.le
  calc
    ∫ ω, ‖s.indicator (f i) ω‖ ∂P ≤ ∫ ω, C ^ (1 - q) * ‖f i ω‖ ^ q ∂P := by
      apply integral_mono (memLp_one_iff_integrable.1 htail).norm ((hint i).const_mul _)
      intro ω
      by_cases hω : ω ∈ s
      · simp only [Set.indicator_of_mem hω]
        change C.toNNReal ≤ ‖f i ω‖₊ at hω
        have hCaNN : (C.toNNReal : ℝ) ≤ ‖f i ω‖ := by exact_mod_cast hω
        have hCa : C ≤ ‖f i ω‖ := by
          simpa only [coe_nnnorm, Real.coe_toNNReal _ hC.le] using hCaNN
        have ha : 0 < ‖f i ω‖ := hC.trans_le hCa
        have hCq : C ^ (q - 1) ≤ ‖f i ω‖ ^ (q - 1) :=
          Real.rpow_le_rpow hC.le hCa (sub_nonneg.mpr hq.le)
        have hfactor : C ^ (1 - q) * C ^ (q - 1) = 1 := by
          rw [← Real.rpow_add hC]
          simp
        calc
          ‖f i ω‖ = (C ^ (1 - q) * C ^ (q - 1)) * ‖f i ω‖ := by rw [hfactor, one_mul]
          _ ≤ (C ^ (1 - q) * ‖f i ω‖ ^ (q - 1)) * ‖f i ω‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCq (Real.rpow_nonneg hC.le _)) ha.le
          _ = C ^ (1 - q) * ‖f i ω‖ ^ q := by
            rw [mul_assoc, ← Real.rpow_add_one ha.ne', sub_add_cancel]
      · simp only [Set.indicator_of_notMem hω, norm_zero]
        positivity
    _ = C ^ (1 - q) * ∫ ω, ‖f i ω‖ ^ q ∂P := integral_const_mul _ _
    _ ≤ C ^ (1 - q) * B :=
      mul_le_mul_of_nonneg_left (hbound i) (Real.rpow_nonneg hC.le _)


/-- Convergence in measure plus a uniform higher-moment bound gives convergence of all lower
absolute moments, together with the integrability of the approximating and limiting moments. -/
private theorem integral_abs_rpow_tendsto_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {p r B : ℝ}
    (hp : 0 < p) (hpr : p < r) (hY : ∀ N, AEMeasurable (Y N) P) (hZ : AEMeasurable Z P)
    (hYr : ∀ N, Integrable (fun ω => |Y N ω| ^ r) P)
    (hbound : ∀ N, ∫ ω, |Y N ω| ^ r ∂P ≤ B) (hZr : Integrable (fun ω => |Z ω| ^ r) P)
    (hconv : TendstoInMeasure P Y atTop Z) :
    (∀ N, Integrable (fun ω => |Y N ω| ^ p) P) ∧
      Integrable (fun ω => |Z ω| ^ p) P ∧
      Tendsto (fun N => ∫ ω, |Y N ω| ^ p ∂P) atTop (𝓝 (∫ ω, |Z ω| ^ p ∂P)) := by
  have hr : 0 < r := hp.trans hpr
  have hq : 1 < r / p := by
    apply (lt_div_iff₀ hp).2
    simpa using hpr
  let F : ℕ → Ω → ℝ := fun N ω => |Y N ω| ^ p
  let G : Ω → ℝ := fun ω => |Z ω| ^ p
  have hF (N : ℕ) : AEMeasurable (F N) P := (hY N).norm.pow_const p
  have hG : AEMeasurable G P := hZ.norm.pow_const p
  have hYp (N : ℕ) : Integrable (F N) P := by
    exact integrable_norm_rpow_of_le (hY N).aestronglyMeasurable hp.le hr.le hpr.le (hYr N)
  have hZp : Integrable G P := by
    exact integrable_norm_rpow_of_le hZ.aestronglyMeasurable hp.le hr.le hpr.le hZr
  have hFq (N : ℕ) : (fun ω => ‖F N ω‖ ^ (r / p)) = (fun ω => |Y N ω| ^ r) := by
    funext ω
    simp only [F, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [← Real.rpow_mul (abs_nonneg _) p (r / p)]
    congr 1
    field_simp
  have hGq : (fun ω => ‖G ω‖ ^ (r / p)) = (fun ω => |Z ω| ^ r) := by
    funext ω
    simp only [G, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [← Real.rpow_mul (abs_nonneg _) p (r / p)]
    congr 1
    field_simp
  have hFqr (N : ℕ) : Integrable (fun ω => ‖F N ω‖ ^ (r / p)) P := by
    rw [hFq]
    exact hYr N
  have hFqbound (N : ℕ) : ∫ ω, ‖F N ω‖ ^ (r / p) ∂P ≤ B := by
    rw [hFq]
    exact hbound N
  have hUI : UnifIntegrable F 1 P :=
    unifIntegrable_one_of_moment_bound hq hF hFqr hFqbound
  have hFconv : TendstoInMeasure P F atTop G := by
    rw [exists_seq_tendstoInMeasure_atTop_iff (fun N => (hF N).aestronglyMeasurable)]
    intro ns hns
    obtain ⟨ns', hns', hae⟩ := (hconv.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hae] with ω hω
    have hcont : Continuous (fun x : ℝ => |x| ^ p) :=
      continuous_abs.rpow_const (fun _ => Or.inr hp.le)
    exact (hcont.tendsto _).comp hω
  have hLp : Tendsto (fun N => eLpNorm (F N - G) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun N => (hF N).aestronglyMeasurable) (memLp_one_iff_integrable.2 hZp) hUI hFconv
  refine ⟨hYp, hZp, ?_⟩
  exact tendsto_integral_of_L1' G (Eventually.of_forall hYp) hLp

end ChaseEscape.LawLpTransfer

namespace ChaseEscape

/-- Transfer integrability of a lower absolute moment from a random variable to its prescribed
law.  This is a convenient way to discharge the integrability clauses of `ConvInLp`. -/
theorem integrable_abs_rpow_of_map_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {ν : Measure ℝ} {p r : ℝ}
    (hp : 0 ≤ p) (hpr : p ≤ r) (hf : AEMeasurable f P) (hflaw : P.map f = ν)
    (hfr : Integrable (fun ω => |f ω| ^ r) P) : Integrable (fun x : ℝ => |x| ^ p) ν := by
  have hr : 0 ≤ r := hp.trans hpr
  have hfp : Integrable (fun ω => |f ω| ^ p) P :=
    integrable_norm_rpow_of_le hf.aestronglyMeasurable hp hr hpr hfr
  have hm : Integrable (fun x : ℝ => |x| ^ p) (P.map f) :=
    (integrable_map_measure (by fun_prop) hf).2 (by simpa only [Function.comp_def] using hfp)
  rwa [hflaw] at hm

/-- If real random variables with prescribed laws converge in probability and have uniformly
bounded `r`-moments for some `r > p > 0`, and the limit has finite `r`-moment, then their laws
satisfy `ConvInLp p`. -/
theorem convInLp_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {p r : ℝ}
    (hp : 0 < p) (hpr : p < r) (hY : ∀ N, AEMeasurable (Y N) P) (hZ : AEMeasurable Z P)
    (hYlaw : ∀ N, P.map (Y N) = (μs N : Measure ℝ)) (hZlaw : P.map Z = (μ : Measure ℝ))
    (hYr : ∀ N, Integrable (fun ω => |Y N ω| ^ r) P)
    (hbound : ∃ B : ℝ, ∀ N, ∫ ω, |Y N ω| ^ r ∂P ≤ B)
    (hZr : Integrable (fun ω => |Z ω| ^ r) P)
    (hconv : TendstoInMeasure P Y atTop Z) : ConvInLp p μs μ := by
  obtain ⟨B, hbound⟩ := hbound
  have hYlaw' : ∀ N, HasLaw (Y N) (μs N : Measure ℝ) P := fun N => ⟨hY N, hYlaw N⟩
  have hZlaw' : HasLaw Z (μ : Measure ℝ) P := ⟨hZ, hZlaw⟩
  obtain ⟨hYp, hZp, hmoment⟩ := LawLpTransfer.integral_abs_rpow_tendsto_of_tendstoInMeasure
    hp hpr hY hZ hYr hbound hZr hconv
  refine ⟨WeakWrappers.convInDist_of_tendstoInDistribution hYlaw' hZlaw'
    (hconv.tendstoInDistribution hY), ?_, ?_, ?_⟩
  · exact fun N => integrable_abs_rpow_of_map_of_le hp.le hpr.le (hY N) (hYlaw N) (hYr N)
  · exact integrable_abs_rpow_of_map_of_le hp.le hpr.le hZ hZlaw hZr
  · have hIntY (N : ℕ) : ∫ x, |x| ^ p ∂(μs N : Measure ℝ) = ∫ ω, |Y N ω| ^ p ∂P := by
      symm
      simpa only [Function.comp_def] using
        (hYlaw' N).integral_comp (f := fun x : ℝ => |x| ^ p) (by fun_prop)
    have hIntZ : ∫ x, |x| ^ p ∂(μ : Measure ℝ) = ∫ ω, |Z ω| ^ p ∂P := by
      symm
      simpa only [Function.comp_def] using
        hZlaw'.integral_comp (f := fun x : ℝ => |x| ^ p) (by fun_prop)
    simpa only [hIntY, hIntZ] using hmoment

/-- Almost-sure convergence with uniformly bounded `r`-moments implies `ConvInLp p` for every
`0 < p < r`. -/
theorem convInLp_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {p r : ℝ}
    (hp : 0 < p) (hpr : p < r) (hY : ∀ N, AEMeasurable (Y N) P) (hZ : AEMeasurable Z P)
    (hYlaw : ∀ N, P.map (Y N) = (μs N : Measure ℝ)) (hZlaw : P.map Z = (μ : Measure ℝ))
    (hYr : ∀ N, Integrable (fun ω => |Y N ω| ^ r) P)
    (hbound : ∃ B : ℝ, ∀ N, ∫ ω, |Y N ω| ^ r ∂P ≤ B)
    (hZr : Integrable (fun ω => |Z ω| ^ r) P)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun N => Y N ω) atTop (𝓝 (Z ω))) : ConvInLp p μs μ := by
  exact convInLp_of_tendstoInMeasure hp hpr hY hZ hYlaw hZlaw hYr hbound hZr
    (tendstoInMeasure_of_tendsto_ae (fun N => (hY N).aestronglyMeasurable) hconv)

/-- The in-probability transfer theorem with the limit's finite `r`-moment stated directly for
its prescribed law `μ`, so no separate moment hypothesis on `Z` is needed. -/
theorem convInLp_of_tendstoInMeasure_of_limit_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {p r : ℝ}
    (hp : 0 < p) (hpr : p < r) (hY : ∀ N, AEMeasurable (Y N) P) (hZ : AEMeasurable Z P)
    (hYlaw : ∀ N, P.map (Y N) = (μs N : Measure ℝ)) (hZlaw : P.map Z = (μ : Measure ℝ))
    (hYr : ∀ N, Integrable (fun ω => |Y N ω| ^ r) P)
    (hbound : ∃ B : ℝ, ∀ N, ∫ ω, |Y N ω| ^ r ∂P ≤ B)
    (hμr : Integrable (fun x : ℝ => |x| ^ r) (μ : Measure ℝ))
    (hconv : TendstoInMeasure P Y atTop Z) : ConvInLp p μs μ := by
  have hr : 0 < r := hp.trans hpr
  have hmap : Integrable (fun x : ℝ => |x| ^ r) (P.map Z) := by rwa [hZlaw]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ r) (P.map Z) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hr.le)).aestronglyMeasurable
  have hZr' : Integrable ((fun x : ℝ => |x| ^ r) ∘ Z) P :=
    (integrable_map_measure (f := Z) (g := fun x : ℝ => |x| ^ r) hmeas hZ).1 hmap
  have hZr : Integrable (fun ω => |Z ω| ^ r) P := by
    simpa only [Function.comp_def] using hZr'
  exact convInLp_of_tendstoInMeasure hp hpr hY hZ hYlaw hZlaw hYr hbound hZr hconv

/-- The almost-sure transfer theorem with the limit's finite `r`-moment stated for `μ`. -/
theorem convInLp_of_tendsto_ae_of_limit_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {p r : ℝ}
    (hp : 0 < p) (hpr : p < r) (hY : ∀ N, AEMeasurable (Y N) P) (hZ : AEMeasurable Z P)
    (hYlaw : ∀ N, P.map (Y N) = (μs N : Measure ℝ)) (hZlaw : P.map Z = (μ : Measure ℝ))
    (hYr : ∀ N, Integrable (fun ω => |Y N ω| ^ r) P)
    (hbound : ∃ B : ℝ, ∀ N, ∫ ω, |Y N ω| ^ r ∂P ≤ B)
    (hμr : Integrable (fun x : ℝ => |x| ^ r) (μ : Measure ℝ))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun N => Y N ω) atTop (𝓝 (Z ω))) : ConvInLp p μs μ := by
  exact convInLp_of_tendstoInMeasure_of_limit_moment hp hpr hY hZ hYlaw hZlaw hYr hbound hμr
    (tendstoInMeasure_of_tendsto_ae (fun N => (hY N).aestronglyMeasurable) hconv)

end ChaseEscape
