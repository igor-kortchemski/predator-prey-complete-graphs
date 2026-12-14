module

public import ChaseEscape.Clocks
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.Basic

/-!
# Kendall's logarithmic construction of Yule birth times

The cumulative sums of independent unit exponentials give the birth epochs after a
logarithmic time change. Weighted joint tails identify the laws of the successive gaps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ChaseEscape.Y3

/-- The measure of the Kendall stream of independent unit exponentials. -/
noncomputable def P : Measure (ℕ → ℝ) := yuleMeasure 1

/-- The accumulated Poisson time, including the initial coordinate. -/
def H (j : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (j + 1), ω i

/-- The time of the (j)-th birth in the logarithmic construction. -/
noncomputable def Jyule (c : ℝ) (j : ℕ) (ω : ℕ → ℝ) : ℝ :=
  c⁻¹ * Real.log (H j ω / ω 0)

/-- The gap ending at the (j)-th birth, for (j ge 1). -/
noncomputable def Lgap (c : ℝ) (j : ℕ) (ω : ℕ → ℝ) : ℝ :=
  c⁻¹ * Real.log (H j ω / H (j - 1) ω)

@[simp] lemma H_zero (ω : ℕ → ℝ) : H 0 ω = ω 0 := by simp [H]

/-- The accumulated time increases by the fresh coordinate. -/
lemma H_succ (j : ℕ) (ω : ℕ → ℝ) : H (j + 1) ω = H j ω + ω (j + 1) :=
  Finset.sum_range_succ _ _

/-- Finite accumulated times are measurable. -/
@[fun_prop] lemma measurable_H (j : ℕ) : Measurable (H j) := by
  unfold H
  fun_prop

/-- The logarithmic epochs are measurable. -/
@[fun_prop] lemma measurable_Jyule (c : ℝ) (j : ℕ) : Measurable (Jyule c j) := by
  unfold Jyule
  fun_prop

/-- The logarithmic gaps are measurable. -/
@[fun_prop] lemma measurable_Lgap (c : ℝ) (j : ℕ) : Measurable (Lgap c j) := by
  unfold Lgap
  fun_prop

private instance expOneProbability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure P := by
  unfold P yuleMeasure
  infer_instance

private lemma evalLaw (i : ℕ) : P.map (fun ω => ω i) = expMeasure 1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) i).map_eq

private lemma indepCoord : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) P :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

private lemma expTailReal {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).real (Ioi t) = Real.exp (-(r * max 0 t)) := by
  let :=  isProbabilityMeasure_expMeasure hr
  have hc := cdf_expMeasure_eq hr t
  rw [cdf_eq_real] at hc
  have h := measureReal_add_measureReal_compl (μ := expMeasure r) (measurableSet_Iic (a := t))
  simp only [compl_Iic, measureReal_def, measure_univ, ENNReal.toReal_one] at h
  change (expMeasure r).real (Iic t) + (expMeasure r).real (Ioi t) = 1 at h
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht]
    rw [ite_eq_left ht] at hc
    linarith
  · rw [max_eq_left (le_of_not_ge ht), mul_zero, neg_zero, Real.exp_zero]
    rw [ite_eq_right ht] at hc
    linarith

private lemma expTail {r : ℝ} (hr : 0 < r) (t : ℝ) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * max 0 t))) := by
  let :=  isProbabilityMeasure_expMeasure hr
  rw [← expTailReal hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Almost surely, every coordinate of the Kendall stream is strictly positive. -/
lemma ae_pos : ∀ᵐ ω ∂P, ∀ i, 0 < ω i := by
  rw [ae_all_iff]
  intro i
  apply (mem_ae_iff_prob_eq_one (measurableSet_Ioi.preimage (measurable_pi_apply i))).2
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Ioi, evalLaw, expTail one_pos]
  simp

private lemma H_pos {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) (j : ℕ) : 0 < H j ω := by
  induction j with
  | zero => simpa using hω 0
  | succ j ih => rw [H_succ]; exact add_pos ih (hω _)

private lemma lintegral_fresh {T : Finset ℕ} {i : ℕ} (hi : i ∉ T)
    (f : (T → ℝ) × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (T.restrict ω, ω i) ∂P) =
      ∫⁻ ω, (∫⁻ y, f (T.restrict ω, y) ∂expMeasure 1) ∂P := by
  have hind : IndepFun T.restrict (fun ω : ℕ → ℝ => ω i) P :=
    (indepCoord.indepFun_finset T {i} (by simpa using hi)
      (fun k => measurable_pi_apply k)).comp measurable_id
        (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : (↑({i} : Finset ℕ) : Set ℕ)))
  have hm : Measurable (fun ω : ℕ → ℝ => (T.restrict ω, ω i)) :=
    (Finset.measurable_restrict T).prodMk (measurable_pi_apply i)
  have hmap := hind.map_prod_eq_prod_map_map
    (show AEMeasurable T.restrict P from (Finset.measurable_restrict T).aemeasurable)
    (show AEMeasurable (fun ω : ℕ → ℝ => ω i) P from (measurable_pi_apply i).aemeasurable)
  rw [← lintegral_map hf hm, hmap, evalLaw, lintegral_prod _ hf.aemeasurable]
  exact lintegral_map (hf.lintegral_prod_right') (Finset.measurable_restrict T)

private lemma weighted_exp_tail (x s a : ℝ) (ha : 0 ≤ a) (hs : 0 < s + 1) :
    (∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-(s * (x + y)))) ∂expMeasure 1) =
      ENNReal.ofReal (Real.exp (-(s * x + (s + 1) * a)) / (s + 1)) := by
  change (∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-(s * (x + y))))
    ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hm (by fun_prop) measurableSet_Ioi]
  -- Only the values of the density on the integration ray matter.
  calc
    _ = ∫⁻ y in Ioi a, ENNReal.ofReal (Real.exp (-(s * x)) *
        Real.exp (-(s + 1) * y)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [Pi.mul_apply]
      rw [exponentialPDF_of_nonneg (ha.trans (le_of_lt hy))]
      simp only [one_mul]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    _ = _ := by
      have hneg : -(s + 1) < 0 := neg_lt_zero.mpr hs
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_Ioi hneg a).const_mul _) (ae_of_all _ fun _ => by positivity),
        integral_const_mul, integral_exp_mul_Ioi hneg]
      congr 1
      rw [show -(s * x + (s + 1) * a) = -(s * x) + (-(s + 1) * a) by ring,
        Real.exp_add, neg_div_neg_eq]
      ring

private def tail (a : ℕ → ℝ) (j : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∀ i < j, a i * H i ω < ω (i + 1)}

private lemma measurable_tail (a : ℕ → ℝ) (j : ℕ) : MeasurableSet (tail a j) := by
  have heq : tail a j = ⋂ i ∈ Finset.range j, {ω | a i * H i ω < ω (i + 1)} := by
    ext ω
    simp [tail]
  rw [heq]
  exact (Finset.range j).measurableSet_biInter fun i _ =>
    measurableSet_lt (measurable_const.mul (measurable_H i)) (measurable_pi_apply (i + 1))

private noncomputable def weight (a : ℕ → ℝ) (j : ℕ) (s : ℝ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  (tail a j).indicator (fun ω => ENNReal.ofReal (Real.exp (-(s * H j ω)))) ω

@[fun_prop] private lemma measurable_weight (a : ℕ → ℝ) (j : ℕ) (s : ℝ) :
    Measurable (weight a j s) :=
  ((measurable_const.mul (measurable_H j)).neg.exp.ennreal_ofReal).indicator (measurable_tail a j)

private def fill (T : Finset ℕ) (z : T → ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ T then z ⟨i, hi⟩ else 0

@[fun_prop] private lemma measurable_fill (T : Finset ℕ) : Measurable (fill T) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : i ∈ T
  · simpa [fill, hi] using (measurable_pi_apply (⟨i, hi⟩ : (↑T : Set ℕ)))
  · simp [fill, hi, measurable_const]

private lemma H_fill (j k : ℕ) (hkj : k ≤ j) (ω : ℕ → ℝ) :
    H k (fill (Finset.range (j + 1)) ((Finset.range (j + 1)).restrict ω)) = H k ω := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ∈ Finset.range (j + 1) :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_succ hkj))
  simp [fill, hi', Finset.restrict]

private lemma mem_tail_fill (j : ℕ) (a : ℕ → ℝ) (ω : ℕ → ℝ) :
    fill (Finset.range (j + 1)) ((Finset.range (j + 1)).restrict ω) ∈ tail a j ↔
      ω ∈ tail a j := by
  change (∀ i < j, _) ↔ (∀ i < j, _)
  have heq (i : ℕ) (hi : i < j) : i + 1 ∈ Finset.range (j + 1) :=
    Finset.mem_range.mpr (Nat.succ_lt_succ hi)
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [H_fill j i hi.le]
    simp [fill, heq i hi, Finset.restrict]

private lemma weight_step (a : ℕ → ℝ) (j : ℕ) (s : ℝ) (ha : 0 ≤ a j) (hs : 0 ≤ s) :
    (∫⁻ ω, weight a (j + 1) s ω ∂P) =
      ENNReal.ofReal (s + 1)⁻¹ * ∫⁻ ω, weight a j (s + (s + 1) * a j) ω ∂P := by
  let T := Finset.range (j + 1)
  let A : Set ((T → ℝ) × ℝ) :=
    (fun z => fill T z.1) ⁻¹' tail a j ∩ {z | a j * H j (fill T z.1) < z.2}
  let f : (T → ℝ) × ℝ → ℝ≥0∞ :=
    A.indicator (fun z => ENNReal.ofReal (Real.exp (-(s * (H j (fill T z.1) + z.2)))))
  have hA : MeasurableSet A := ((measurable_tail a j).preimage (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) measurable_snd)
  have hf : Measurable f := Measurable.indicator (by fun_prop) hA
  have hcomp (ω : ℕ → ℝ) : weight a (j + 1) s ω = f (T.restrict ω, ω (j + 1)) := by
    have htail : ω ∈ tail a (j + 1) ↔ ω ∈ tail a j ∧ a j * H j ω < ω (j + 1) := by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
      · rintro ⟨h, hj⟩ i hi
        by_cases hij : i = j
        · simpa [hij] using hj
        · exact h i (by omega)
    have hmem : (T.restrict ω, ω (j + 1)) ∈ A ↔ ω ∈ tail a (j + 1) := by
      change (_ ∈ tail a j ∧ a j * H j _ < ω (j + 1)) ↔ _
      rw [htail, mem_tail_fill, H_fill j j le_rfl]
    have hh : H j (fill T (T.restrict ω)) = H j ω := H_fill j j le_rfl ω
    simp only [weight, f, indicator, hh, H_succ]
    by_cases h : ω ∈ tail a (j + 1)
    · rw [ite_eq_left h, ite_eq_left (hmem.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (hmem.not.mpr h)]
  simp_rw [hcomp]
  rw [lintegral_fresh (by simp [T]) f hf,
    ← lintegral_const_mul _ (measurable_weight a j _)]
  apply lintegral_congr_ae
  filter_upwards [ae_pos] with ω hω
  have hs' : 0 < s + 1 := by linarith
  by_cases h : ω ∈ tail a j
  · have heq (y : ℝ) : f (T.restrict ω, y) =
        (Ioi (a j * H j ω)).indicator
          (fun y => ENNReal.ofReal (Real.exp (-(s * (H j ω + y))))) y := by
      simp only [f, A, indicator, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        T, mem_tail_fill, H_fill j j le_rfl, h, true_and, mem_Ioi]
    simp_rw [heq]
    rw [lintegral_indicator measurableSet_Ioi,
      weighted_exp_tail _ _ _ (mul_nonneg ha (H_pos hω j).le) hs']
    rw [weight, indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_inv_mul]
    congr 3
    ring
  · have heq (y : ℝ) : f (T.restrict ω, y) = 0 := by
      apply indicator_of_notMem
      simp only [A, mem_inter_iff, mem_preimage, T, mem_tail_fill, h, false_and, not_false_eq_true]
    simp [heq, weight, h]

private lemma weighted_tail (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (j : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ ω, weight a j s ω ∂P) =
      ENNReal.ofReal ((s + 1)⁻¹ ^ (j + 1)) *
        ∏ i ∈ Finset.range j, ENNReal.ofReal ((a i + 1)⁻¹ ^ (i + 1)) := by
  induction j generalizing s with
  | zero =>
    simp only [weight, tail, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, ofPred_true,
      indicator_univ, H_zero, Finset.range_zero, Finset.prod_empty, mul_one, zero_add, pow_one]
    have hm : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-(s * y)))) := by fun_prop
    rw [← lintegral_map hm (measurable_pi_apply 0), evalLaw]
    have hpos : ∀ᵐ y ∂expMeasure 1, y ∈ Ioi (0 : ℝ) :=
      (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 (by rw [expTail one_pos]; simp)
    calc
      _ = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * y))) ∂expMeasure 1 := by
        rw [← lintegral_indicator measurableSet_Ioi]
        exact lintegral_congr_ae (hpos.mono fun y hy => (indicator_of_mem hy (fun y => ENNReal.ofReal (Real.exp (-(s * y))))).symm)
      _ = _ := by
        simpa [one_div] using (weighted_exp_tail 0 s 0 le_rfl (by linarith : 0 < s + 1))
  | succ j ih =>
    have hu := add_nonneg hs (mul_nonneg (by positivity : 0 ≤ s + 1) (ha j))
    rw [weight_step a j s (ha j) hs, ih _ hu, Finset.prod_range_succ]
    have heq : s + (s + 1) * a j + 1 = (s + 1) * (a j + 1) := by ring
    have hsp : 0 ≤ (s + 1)⁻¹ := by positivity
    rw [heq, mul_inv, mul_pow, ENNReal.ofReal_mul (pow_nonneg hsp _),
      show j + 1 + 1 = (j + 1).succ by rfl, pow_succ ((s + 1)⁻¹) (j + 1),
      ENNReal.ofReal_mul (by positivity)]
    ring

private lemma gap_gt {c : ℝ} (hc : 0 < c) {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i)
    (i : ℕ) (t : ℝ) :
    t < Lgap c (i + 1) ω ↔ (Real.exp (c * max 0 t) - 1) * H i ω < ω (i + 1) := by
  have hh := H_pos hω i
  have hratio : 0 < H (i + 1) ω / H i ω := div_pos (H_pos hω _) hh
  have h (u : ℝ) : u < Lgap c (i + 1) ω ↔
      (Real.exp (c * u) - 1) * H i ω < ω (i + 1) := by
    unfold Lgap
    rw [Nat.add_sub_cancel, lt_inv_mul_iff₀ hc, Real.lt_log_iff_exp_lt hratio,
      lt_div_iff₀ hh, H_succ, sub_mul, one_mul]
    constructor <;> intro hh' <;> linarith
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht, h]
  · have h0 : 0 < Lgap c (i + 1) ω := (h 0).2 (by simpa using hω (i + 1))
    rw [max_eq_left (le_of_not_ge ht)]
    simp [lt_trans (lt_of_not_ge ht) h0, hω (i + 1)]

private lemma finite_gap_tails {c : ℝ} (hc : 0 < c) (S : Finset ℕ) (t : ℕ → ℝ) :
    P (⋂ i ∈ S, Lgap c (i + 1) ⁻¹' Ioi (t i)) =
      ∏ i ∈ S, expMeasure (c * ((i : ℝ) + 1)) (Ioi (t i)) := by
  classical
  let j := S.sup id + 1
  let a : ℕ → ℝ := fun i => if i ∈ S then Real.exp (c * max 0 (t i)) - 1 else 0
  have ha (i : ℕ) : 0 ≤ a i := by
    by_cases hi : i ∈ S
    · simpa only [a, ite_eq_left hi, sub_nonneg, Real.one_le_exp_iff] using
        mul_nonneg hc.le (le_max_left 0 (t i))
    · simp [a, hi]
  have hS : S ⊆ Finset.range j := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have heq : (⋂ i ∈ S, Lgap c (i + 1) ⁻¹' Ioi (t i)) =ᵐ[P] tail a j := by
    filter_upwards [ae_pos] with ω hω
    simp only [mem_iInter, mem_preimage, mem_Ioi]
    apply propext
    change (∀ i ∈ S, t i < Lgap c (i + 1) ω) ↔ ∀ i < j, a i * H i ω < ω (i + 1)
    constructor
    · intro h i hi
      by_cases hiS : i ∈ S
      · simpa only [a, ite_eq_left hiS] using (gap_gt hc hω i (t i)).1 (h i hiS)
      · simpa [a, hiS] using hω (i + 1)
    · intro h i hi
      refine (gap_gt hc hω i (t i)).2 ?_
      simpa only [a, ite_eq_left hi] using h i (Finset.mem_range.mp (hS hi))
  have h := weighted_tail a ha j 0 le_rfl
  have hw : weight a j 0 = (tail a j).indicator 1 := by
    funext ω
    simp [weight, Pi.one_def]
  rw [hw, lintegral_indicator_one (measurable_tail a j)] at h
  simp only [zero_add, inv_one, one_pow, ENNReal.ofReal_one, one_mul] at h
  rw [measure_congr heq, h, ← Finset.prod_subset hS (fun i _ hi => by simp [a, hi])]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [expTail (by positivity), show a i + 1 = Real.exp (c * max 0 (t i)) by simp [a, hi],
    ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Each gap ending at the ((i+1))-st birth has exponential rate (c(i+1)). -/
lemma hasLaw_Lgap {c : ℝ} (hc : 0 < c) (i : ℕ) :
    HasLaw (Lgap c (i + 1)) (expMeasure (c * ((i : ℝ) + 1))) P := by
  refine ⟨(measurable_Lgap _ _).aemeasurable, ?_⟩
  let := isProbabilityMeasure_expMeasure (r := c * ((i : ℝ) + 1)) (by positivity)
  apply Measure.ext_of_Iic
  intro t
  have h := finite_gap_tails hc {i} (fun _ => t)
  simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton] at h
  rw [← Measure.map_apply (measurable_Lgap c (i + 1)) measurableSet_Ioi] at h
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, h]

/-- The gaps of the logarithmic construction are mutually independent. -/
lemma iIndepFun_Lgap {c : ℝ} (hc : 0 < c) :
    iIndepFun (fun i ω => Lgap c (i + 1) ω) P := by
  rw [iIndepFun_iff_iIndep]
  let π := fun i => preimage (Lgap c (i + 1)) '' (range Ioi : Set (Set ℝ))
  apply iIndepSets.iIndep (fun i => (measurable_Lgap c (i + 1)).comap_le) π
  · exact fun i => isPiSystem_Ioi.comap (Lgap c (i + 1))
  · intro i
    change (borel ℝ).comap _ = _
    rw [borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
  · rw [iIndepSets_iff]
    intro S sets hsets
    classical
    have hex (i : ℕ) : ∃ t : ℝ, i ∈ S → sets i = Lgap c (i + 1) ⁻¹' Ioi t := by
      by_cases hi : i ∈ S
      · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hsets i hi
        exact ⟨t, fun _ => ht.symm⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose t ht using hex
    calc
      _ = P (⋂ i ∈ S, Lgap c (i + 1) ⁻¹' Ioi (t i)) := by
        congr 1
        ext ω
        simp only [mem_iInter]
        exact forall_congr' fun i => forall_congr' fun hi => by rw [ht i hi]
      _ = ∏ i ∈ S, expMeasure (c * ((i : ℝ) + 1)) (Ioi (t i)) := finite_gap_tails hc S t
      _ = _ := Finset.prod_congr rfl fun i hi => by
        rw [ht i hi, ← Measure.map_apply (measurable_Lgap c (i + 1)) measurableSet_Ioi,
          (hasLaw_Lgap hc i).map_eq]

/-- The logarithmic gap sequence has the product law of the Yule gaps. -/
lemma hasLaw_gapSequence {c : ℝ} (hc : 0 < c) :
    HasLaw (fun ω i => Lgap c (i + 1) ω)
      (Measure.infinitePi fun i : ℕ => expMeasure (c * ((i : ℝ) + 1))) P :=
  (iIndepFun_Lgap hc).hasLaw_infinitePi (hasLaw_Lgap hc)
    (measurable_pi_iff.mpr (fun i => measurable_Lgap c (i + 1))).aemeasurable

/-- The gap is almost surely the difference of consecutive logarithmic epochs. -/
lemma ae_Jyule_sub (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ j, Jyule c (j + 1) ω - Jyule c j ω = Lgap c (j + 1) ω := by
  filter_upwards [ae_pos] with ω hω j
  simp only [Jyule, Lgap, Nat.add_sub_cancel]
  rw [Real.log_div (H_pos hω (j + 1)).ne' (hω 0).ne',
    Real.log_div (H_pos hω j).ne' (hω 0).ne',
    Real.log_div (H_pos hω (j + 1)).ne' (H_pos hω j).ne']
  ring

@[simp] private lemma Jyule_zero (c : ℝ) (ω : ℕ → ℝ) : Jyule c 0 ω = 0 := by
  simp [Jyule, Real.log_div_self]

/-- The epochs are almost surely the partial sums of their successive gaps. -/
lemma ae_Jyule_eq_sum (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ j, Jyule c j ω = ∑ i ∈ Finset.range j, Lgap c (i + 1) ω := by
  filter_upwards [ae_Jyule_sub c] with ω hω j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih, ← hω j]
    ring

/-- The joint law of the epochs is the law of partial sums of independent exponential
gaps of rates (c, 2c, 3c, ldots), as in Proposition 1.3(i). -/
lemma hasLaw_epochs {c : ℝ} (hc : 0 < c) :
    HasLaw (fun ω j => Jyule c j ω)
      ((Measure.infinitePi fun i : ℕ => expMeasure (c * ((i : ℝ) + 1))).map
        (fun (x : ℕ → ℝ) j => ∑ i ∈ Finset.range j, x i)) P := by
  let F : (ℕ → ℝ) → (ℕ → ℝ) := fun x j => ∑ i ∈ Finset.range j, x i
  have hF : Measurable F := measurable_pi_iff.mpr (fun _ => by unfold F; fun_prop)
  refine ((⟨hF.aemeasurable, rfl⟩ : HasLaw F _ _).comp (hasLaw_gapSequence hc)).congr ?_
  exact (ae_Jyule_eq_sum c).mono fun ω hω => funext hω

private def after (j : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range j, ω (i + 1)

@[fun_prop] private lemma measurable_after (j : ℕ) : Measurable (after j) := by
  unfold after
  fun_prop

private lemma H_eq_add_after (j : ℕ) (ω : ℕ → ℝ) : H j ω = ω 0 + after j ω := by
  rw [H, Finset.sum_range_succ', after, add_comm]

private lemma after_nonneg {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) (j : ℕ) :
    0 ≤ after j ω := Finset.sum_nonneg fun i _ => (hω (i + 1)).le

private lemma after_pos {ω : ℕ → ℝ} (hω : ∀ i, 0 < ω i) (j : ℕ) :
    0 < after (j + 1) ω := by
  rw [after, Finset.sum_range_succ]
  exact add_pos_of_nonneg_of_pos (after_nonneg hω j) (hω (j + 1))

private lemma laplace_coord (i : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    mgf (fun ω => ω i) P (-s) = (s + 1)⁻¹ := by
  have h := weighted_tail (fun _ => 0) (fun _ => le_rfl) 0 s hs
  have hw : weight (fun _ => 0) 0 s = (fun ω => ENNReal.ofReal (Real.exp (-(s * ω 0)))) := by
    funext ω
    simp [weight, tail]
  simp only [hw, zero_add, pow_one, Finset.range_zero, Finset.prod_empty, mul_one] at h
  have hm : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-(s * y)))) := by fun_prop
  rw [← lintegral_map hm (measurable_pi_apply 0), evalLaw] at h
  have hm' : Measurable (fun ω : ℕ → ℝ => Real.exp (-s * ω i)) := by fun_prop
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
      hm'.aestronglyMeasurable]
  simp_rw [neg_mul]
  rw [← lintegral_map hm (measurable_pi_apply i), evalLaw, h, ENNReal.toReal_ofReal (by positivity)]

private lemma laplace_after (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    mgf (after j) P (-s) = (s + 1)⁻¹ ^ j := by
  have hind := indepCoord.precomp Nat.succ_injective
  have heq : after j = ∑ i ∈ Finset.range j, fun ω : ℕ → ℝ => ω (i + 1) := by
    funext ω
    simp [after, Finset.sum_apply]
  rw [heq]
  rw [hind.mgf_sum (fun i => measurable_pi_apply (i + 1))]
  simp [laplace_coord _ hs]

private lemma prob_after_le_base (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | s * after j ω ≤ ω 0} = (s + 1)⁻¹ ^ j := by
  let T := (Finset.range j).map (⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ)
  have h0 : 0 ∉ T := by simp [T]
  let g : (T → ℝ) → ℝ := fun z => after j (fill T z)
  have hg : Measurable g := (measurable_after j).comp (measurable_fill T)
  have hg_eq (ω : ℕ → ℝ) : g (T.restrict ω) = after j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i + 1 ∈ T := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    simp [fill, hi', Finset.restrict]
  let A : Set ((T → ℝ) × ℝ) := {z | s * g z.1 ≤ z.2}
  have hA : MeasurableSet A := measurableSet_le (measurable_const.mul (hg.comp measurable_fst))
    measurable_snd
  let f : (T → ℝ) × ℝ → ℝ≥0∞ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hcomp (ω : ℕ → ℝ) :
      ({ω | s * after j ω ≤ ω 0} : Set (ℕ → ℝ)).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
        f (T.restrict ω, ω 0) := by
    simp [f, A, indicator, hg_eq]
  have hinner (ω : ℕ → ℝ) :
      (∫⁻ y, f (T.restrict ω, y) ∂expMeasure 1) = expMeasure 1 (Ici (s * after j ω)) := by
    have heq (y : ℝ) : f (T.restrict ω, y) = (Ici (s * after j ω)).indicator 1 y := by
      simp [f, A, indicator, hg_eq]
    simp_rw [heq]
    exact lintegral_indicator_one measurableSet_Ici
  have hprob : P {ω | s * after j ω ≤ ω 0} =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * after j ω)) ∂P := by
    have hm : MeasurableSet {ω | s * after j ω ≤ ω 0} :=
      measurableSet_le (by fun_prop) (measurable_pi_apply 0)
    rw [← lintegral_indicator_one hm]
    simp_rw [hcomp]
    rw [lintegral_fresh h0 f hf]
    simp_rw [hinner]
    apply lintegral_congr_ae
    filter_upwards [ae_pos] with ω hω
    let : NullSingletonClass (expMeasure 1) :=
      nullSingletonClass_withDensity (μ := volume) (exponentialPDF 1)
    rw [← measure_congr Ioi_ae_eq_Ici, expTail one_pos,
      max_eq_right (mul_nonneg hs (after_nonneg hω j)), one_mul, neg_mul]
  rw [measureReal_def, hprob, ← laplace_after j hs, mgf]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
    (((measurable_after j).const_mul (-s)).exp.aestronglyMeasurable)).symm

/-- For nonnegative (t), the (j)-th logarithmic epoch has distribution function
((1-e^{-ct})^j). -/
lemma Jyule_cdf {c : ℝ} (hc : 0 < c) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Jyule c j ω ≤ t} = (1 - Real.exp (-(c * t))) ^ j := by
  rcases j with _ | j
  · simp [ht, measureReal_def]
  rcases ht.eq_or_lt with rfl | ht'
  · have heq : {ω | Jyule c (j + 1) ω ≤ 0} =ᵐ[P] (∅ : Set (ℕ → ℝ)) := by
      filter_upwards [ae_pos] with ω hω
      have hh : 1 < H (j + 1) ω / ω 0 := by
        rw [lt_div_iff₀ (hω 0), one_mul, H_eq_add_after]
        linarith [after_pos hω j]
      have hpos : 0 < Jyule c (j + 1) ω := mul_pos (inv_pos.mpr hc) (Real.log_pos hh)
      simp [hpos.not_ge]
    simp [measureReal_def, measure_congr heq]
  · have hk : 0 < Real.exp (c * t) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc ht'))
    have heq : {ω | Jyule c (j + 1) ω ≤ t} =ᵐ[P]
        {ω | (Real.exp (c * t) - 1)⁻¹ * after (j + 1) ω ≤ ω 0} := by
      filter_upwards [ae_pos] with ω hω
      apply propext
      unfold Jyule
      rw [inv_mul_le_iff₀ hc, Real.log_le_iff_le_exp (div_pos (H_pos hω _) (hω 0)),
        div_le_iff₀ (hω 0), H_eq_add_after, inv_mul_le_iff₀ hk, sub_mul, one_mul]
      constructor <;> intro h <;> linarith [mul_comm (ω 0) (Real.exp (c * t))]
    rw [measureReal_def, measure_congr heq, ← measureReal_def,
      prob_after_le_base (j + 1) (inv_nonneg.mpr hk.le)]
    congr 1
    rw [Real.exp_neg]
    have hn : Real.exp (c * t) ≠ 0 := Real.exp_ne_zero _
    have hkn := hk.ne'
    field_simp [hn, hkn]
    ring

end ChaseEscape.Y3
