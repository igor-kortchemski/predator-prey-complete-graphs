module

public import ChaseEscape.Calc.Exp
public import ChaseEscape.Clocks.Streams
public import ChaseEscape.Yule.Kendall
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Probability.Moments.IntegrableExpMul

/-! # Finite-dimensional laws of the exponential renewal process -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ChaseEscape.Renewal

local notation "P" => poissonGapMeasure
local notation "E" => expMeasure 1

private instance : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos

private instance : IsProbabilityMeasure P := by
  unfold poissonGapMeasure
  infer_instance

private def epoch (n : ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range n, ω i

@[fun_prop] private lemma measurable_epoch (n : ℕ) : Measurable (epoch n) := by
  unfold epoch
  fun_prop

@[simp] private lemma epoch_zero (ω : ℕ → ℝ) : epoch 0 ω = 0 := by simp [epoch]

private lemma epoch_strictMono {ω : ℕ → ℝ} (h : ∀ i, 0 < ω i) :
    StrictMono (fun n => epoch n ω) :=
  strictMono_nat_of_lt_succ fun i => by
    simpa [epoch, Finset.sum_range_succ] using h i

private lemma ae_pos : ∀ᵐ ω ∂P, ∀ i, 0 < ω i := Y3.ae_pos

/-- The renewal count is jointly measurable in the stream and observation time. -/
@[fun_prop] theorem measurable_poissonProc :
    Measurable (fun p : (ℕ → ℝ) × ℝ => poissonProc p.1 p.2) := by
  unfold poissonProc
  refine measurable_ncard.comp (measurable_set_iff.mpr fun i => ?_)
  exact measurable_const.and (measurableSet_setOfPred.mp
    (measurableSet_le ((measurable_epoch i).comp measurable_fst) measurable_snd))

private def bracket (t : ℝ) (m : ℕ) : Set (ℕ → ℝ) :=
  {ω | epoch m ω ≤ t ∧ t < epoch (m + 1) ω}

private lemma measurableSet_bracket (t : ℝ) (m : ℕ) : MeasurableSet (bracket t m) :=
  (measurableSet_le (measurable_epoch m) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_epoch (m + 1)))

private lemma map_eval (i : ℕ) : (P).map (fun ω => ω i) = E :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => E) i).map_eq

private lemma indepCoord : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) P :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

private def cons (x : ℝ) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => ω n

@[fun_prop] private lemma measurable_cons :
    Measurable (fun p : ℝ × (ℕ → ℝ) => cons p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | zero => exact measurable_fst
  | succ i => exact (measurable_pi_apply i).comp measurable_snd

@[simp] private lemma epoch_cons (n : ℕ) (x : ℝ) (ω : ℕ → ℝ) :
    epoch (n + 1) (cons x ω) = x + epoch n ω := by
  simp [epoch, Finset.sum_range_succ', cons, add_comm]

private lemma map_tail : (P).map (fun ω : ℕ → ℝ => fun i => ω (i + 1)) = P := by
  exact Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective

private lemma map_split :
    (P).map (fun ω : ℕ → ℝ => (ω 0, fun i => ω (i + 1))) = (E).prod P := by
  have hd : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]
    simp
  have hi : IndepFun (fun ω : ℕ → ℝ => ω 0) (fun ω : ℕ → ℝ => fun i => ω (i + 1)) P := by
    have H := indepCoord.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
    exact H.comp (measurable_pi_apply ⟨0, by simp⟩)
      (measurable_pi_iff.mpr fun i => measurable_pi_apply ⟨i + 1, ⟨i, rfl⟩⟩)
  rw [hi.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (Measurable.aemeasurable (measurable_pi_iff.mpr fun i => measurable_pi_apply (i + 1))),
    map_eval, map_tail]

private lemma measure_sections {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    P A = ∫⁻ x, P ((cons x) ⁻¹' A) ∂E := by
  let f := fun ω : ℕ → ℝ => (ω 0, fun i => ω (i + 1))
  let C := fun p : ℝ × (ℕ → ℝ) => cons p.1 p.2
  have he : f ⁻¹' (C ⁻¹' A) = A := by
    ext ω
    have h : C (f ω) = ω := by
      funext i
      cases i <;> rfl
    change C (f ω) ∈ A ↔ ω ∈ A
    rw [h]
  conv_lhs => rw [← he]
  rw [← Measure.map_apply (by unfold f; fun_prop) (hA.preimage measurable_cons),
    map_split, Measure.prod_apply (hA.preimage measurable_cons)]
  rfl

private noncomputable def weight (t : ℝ) (m : ℕ) : ℝ := Real.exp (-t) * t ^ m / m.factorial

private lemma weight_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ weight t m := by
  unfold weight
  positivity

private lemma integrate_weight {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∫⁻ x in Icc 0 t, ENNReal.ofReal (weight (t - x) m) ∂E) =
      ENNReal.ofReal (weight t (m + 1)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (weight (t - x) m)) := by
    unfold weight
    fun_prop
  have hd : Measurable (exponentialPDF 1) := by unfold exponentialPDF; fun_prop
  change (∫⁻ x in Icc 0 t, ENNReal.ofReal (weight (t - x) m)
    ∂(volume.withDensity (exponentialPDF 1))) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hd hm measurableSet_Icc]
  let g : ℝ → ℝ := fun x => Real.exp (-t) * (t - x) ^ m / m.factorial
  have hg : Continuous g := by unfold g; fun_prop
  calc
    _ = ∫⁻ x in Icc 0 t, ENNReal.ofReal (g x) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro x hx
      change exponentialPDF 1 x * ENNReal.ofReal (weight (t - x) m) = ENNReal.ofReal (g x)
      rw [exponentialPDF_of_nonneg hx.1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold weight g
      rw [one_mul, one_mul, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    _ = ENNReal.ofReal (∫ x in Icc 0 t, g x) := by
      exact (ofReal_integral_eq_lintegral_ofReal
        (hg.integrableOn_Icc) (ae_restrict_of_forall_mem measurableSet_Icc
          (fun x hx => by dsimp [g]; have := hx.2; positivity))).symm
    _ = _ := by
      congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      unfold g weight
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ m),
        sub_self, sub_zero, integral_pow, Nat.factorial_succ]
      simp only [zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.cast_mul, Nat.cast_succ]
      field_simp

private lemma exp_tail (t : ℝ) :
    E (Ioi t) = ENNReal.ofReal (Real.exp (-max 0 t)) := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht]
    have h := congrArg ENNReal.ofReal (Exp.expMeasure_real_Ioi one_pos ht)
    simpa [one_mul, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  · push Not at ht
    rw [max_eq_left ht.le, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp
      ((Exp.ae_exp_pos one_pos).mono fun _ hx => ht.trans hx)

private lemma residual_law {d : ℝ} (hd : 0 ≤ d) :
    ((E).restrict (Ioi d)).map (fun x => x - d) =
      ENNReal.ofReal (Real.exp (-d)) • E := by
  let μ := ((E).restrict (Ioi d)).map (fun x => x - d)
  let c := ENNReal.ofReal (Real.exp (-d))
  have hm : Measurable (fun x : ℝ => x - d) := by fun_prop
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (c • E) := (E).smul_finite hc
  change μ = c • E
  have hu : μ univ = c := by
    simp [μ, c, Measure.map_apply hm MeasurableSet.univ, exp_tail, max_eq_right hd]
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have htail : μ (Ioi a) = (c • E) (Ioi a) := by
    have he : (fun x => x - d) ⁻¹' Ioi a ∩ Ioi d = Ioi (d + max 0 a) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, add_max, add_zero, max_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [show μ (Ioi a) = E (Ioi (d + max 0 a)) by
      dsimp only [μ]
      rw [Measure.map_apply hm measurableSet_Ioi, Measure.restrict_apply
        (measurableSet_Ioi.preimage hm), he]]
    rw [Measure.smul_apply, smul_eq_mul, exp_tail a, exp_tail, max_eq_right (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simpa [htail, hu, Measure.smul_apply, smul_eq_mul] using
    (show μ ((Ioi a)ᶜ) = (c • E) ((Ioi a)ᶜ) by
      rw [measure_compl measurableSet_Ioi (measure_ne_top _ _),
        measure_compl measurableSet_Ioi (measure_ne_top _ _), htail, hu]
      simp)

private def observe {k : ℕ} (t : Fin k → ℝ) (m : Fin k → ℕ) : Set (ℕ → ℝ) :=
  ⋂ i, bracket (t i) (m i)

private lemma measurableSet_observe {k : ℕ} (t : Fin k → ℝ) (m : Fin k → ℕ) :
    MeasurableSet (observe t m) :=
  MeasurableSet.iInter fun i => measurableSet_bracket (t i) (m i)

private lemma mem_observe {k : ℕ} {t : Fin k → ℝ} {m : Fin k → ℕ} {ω : ℕ → ℝ} :
    ω ∈ observe t m ↔ ∀ i, ω ∈ bracket (t i) (m i) := mem_iInter

private lemma observe_succ {k : ℕ} (t : Fin (k + 1) → ℝ) (m : Fin (k + 1) → ℕ) :
    observe t m = bracket (t 0) (m 0) ∩ observe (t ∘ Fin.succ) (m ∘ Fin.succ) := by
  ext ω
  simp only [mem_observe, mem_inter_iff, Function.comp_apply]
  exact Fin.forall_fin_succ

private lemma section_succ {k : ℕ} {t : Fin k → ℝ} {m : Fin k → ℕ} {x : ℝ} :
    cons x ⁻¹' observe t (fun i => m i + 1) = observe (fun i => t i - x) m := by
  ext ω
  simp only [mem_preimage, mem_observe]
  apply forall_congr'
  intro i
  change (epoch (m i + 1) (cons x ω) ≤ t i ∧ t i < epoch (m i + 1 + 1) (cons x ω)) ↔
    (epoch (m i) ω ≤ t i - x ∧ t i - x < epoch (m i + 1) ω)
  rw [epoch_cons, epoch_cons]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private lemma section_delay {k : ℕ} {t : Fin k → ℝ} {m : Fin k → ℕ} {d x : ℝ}
    (hd : 0 ≤ d) (ht : ∀ i, d ≤ t i) :
    cons x ⁻¹' observe t m = cons (x - d) ⁻¹' observe (fun i => t i - d) m := by
  ext ω
  simp only [mem_preimage, mem_observe]
  apply forall_congr'
  intro i
  have h := ht i
  simp only [bracket, mem_ofPred_eq, epoch_cons]
  cases m i with
  | zero =>
    simp only [epoch_zero, add_zero, hd.trans h, sub_nonneg.mpr h,
      true_and]
    constructor <;> intro hx <;> linarith
  | succ n =>
    rw [epoch_cons, epoch_cons]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]

private lemma measure_observe_zero {k : ℕ} {t : Fin (k + 1) → ℝ} {m : Fin (k + 1) → ℕ}
    (ht : Monotone t) (h0 : 0 ≤ t 0) (hm : m 0 = 0) :
    P (observe t m) = ENNReal.ofReal (Real.exp (-t 0)) *
      P (observe (fun i : Fin k => t i.succ - t 0) (m ∘ Fin.succ)) := by
  let A := observe (fun i : Fin k => t i.succ - t 0) (m ∘ Fin.succ)
  let f := fun y => P (cons y ⁻¹' A)
  have hf : Measurable f :=
    measurable_measure_prodMk_left ((measurableSet_observe _ _).preimage measurable_cons)
  rw [measure_sections (measurableSet_observe _ _)]
  calc
    _ = ∫⁻ x, (Ioi (t 0)).indicator (fun y => f (y - t 0)) x ∂E := by
      apply lintegral_congr
      intro x
      rw [observe_succ, hm]
      by_cases hx : x ∈ Ioi (t 0)
      · rw [indicator_of_mem hx]
        have he : cons x ⁻¹' (bracket (t 0) 0 ∩ observe (t ∘ Fin.succ) (m ∘ Fin.succ)) =
            cons x ⁻¹' observe (t ∘ Fin.succ) (m ∘ Fin.succ) := by
          ext ω
          simp [bracket, h0, mem_Ioi.mp hx]
        rw [he]
        exact congrArg P (section_delay (t := fun i : Fin k => t i.succ)
          (m := m ∘ Fin.succ) h0 (fun i => ht (Fin.zero_le i.succ)))
      · rw [indicator_of_notMem hx]
        have he : cons x ⁻¹' (bracket (t 0) 0 ∩ observe (t ∘ Fin.succ) (m ∘ Fin.succ)) = ∅ := by
          ext ω
          simp [bracket, show ¬ t 0 < x from hx]
        rw [he, measure_empty]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioi,
        ← lintegral_map hf (by fun_prop), residual_law h0, lintegral_smul_measure,
        measure_sections (measurableSet_observe _ _)]
      rfl

private lemma measure_observe_succ {k : ℕ} {t : Fin (k + 1) → ℝ} {m : Fin (k + 1) → ℕ} :
    P (observe t (fun i => m i + 1)) =
      ∫⁻ x in Icc 0 (t 0), P (observe (fun i => t i - x) m) ∂E := by
  rw [measure_sections (measurableSet_observe _ _), ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr_ae
  filter_upwards [Exp.ae_exp_pos (show (0 : ℝ) < 1 by norm_num)] with x hx
  by_cases hxt : x ≤ t 0
  · rw [indicator_of_mem (show x ∈ Icc 0 (t 0) from ⟨hx.le, hxt⟩), section_succ]
  · rw [indicator_of_notMem (fun h => hxt h.2), section_succ]
    have h : ∀ᵐ ω ∂P, ω ∉ observe (fun i => t i - x) m := by
      filter_upwards [ae_pos] with ω hω hmem
      have hh := (mem_observe.mp hmem) 0
      have hn : 0 ≤ epoch (m 0) ω := by
        unfold epoch
        exact Finset.sum_nonneg fun i _ => (hω i).le
      exact hxt (by linarith [hh.1])
    have h' : (observe (fun i => t i - x) m)ᶜ ∈ ae P := h
    simpa only [mem_ae_iff, compl_compl] using h'

private noncomputable def jointWeight :
    (k : ℕ) → (Fin k → ℝ) → (Fin k → ℕ) → ℝ≥0∞
  | 0, _, _ => 1
  | k + 1, t, m => ENNReal.ofReal (weight (t 0) (m 0)) *
      jointWeight k (fun i => t i.succ - t 0) (fun i => m i.succ - m 0)

-- Induct on the observations and the first count. An empty first interval uses
-- the residual gap law, and a nonempty one removes the first arrival.
private lemma measure_observe {k : ℕ} (t : Fin k → ℝ) (m : Fin k → ℕ)
    (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) (hm : Monotone m) :
    P (observe t m) = jointWeight k t m := by
  induction k with
  | zero => simp [observe, jointWeight]
  | succ k ih =>
    suffices h : ∀ n : ℕ, ∀ (t : Fin (k + 1) → ℝ) (m : Fin (k + 1) → ℕ),
        Monotone t → (∀ i, 0 ≤ t i) → Monotone m → m 0 = n →
        P (observe t m) = jointWeight (k + 1) t m by
      exact h (m 0) t m ht h0 hm rfl
    intro n
    induction n with
    | zero =>
      intro t m ht h0 hm hn
      rw [measure_observe_zero ht (h0 0) hn, ih (fun i : Fin k => t i.succ - t 0) (m ∘ Fin.succ)
        (fun i j hij => sub_le_sub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _)
        (fun i => sub_nonneg.mpr (ht (Fin.zero_le i.succ)))
        (fun i j hij => hm (Fin.succ_le_succ_iff.mpr hij))]
      simp [jointWeight, hn, weight, Function.comp_def]
    | succ n ihN =>
      intro t m ht h0 hm hn
      let m' : Fin (k + 1) → ℕ := fun i => m i - 1
      have hm' : ∀ i, m' i + 1 = m i := by
        intro i
        have h := hm (Fin.zero_le i)
        dsimp [m']
        omega
      have hmon' : Monotone m' := fun _ _ hij => Nat.sub_le_sub_right (hm hij) _
      have hhead : m' 0 = n := by
        have h := hm' 0
        omega
      let C := jointWeight k (fun i : Fin k => t i.succ - t 0)
        (fun i : Fin k => m i.succ - m 0)
      have hC (x : ℝ) :
          jointWeight k (fun i : Fin k => (t i.succ - x) - (t 0 - x))
            (fun i : Fin k => m' i.succ - m' 0) = C := by
        unfold C
        congr 1
        · funext i
          ring
        · funext i
          have ha := hm' i.succ
          have hb := hm' 0
          omega
      conv_lhs =>
        rw [show m = fun i => m' i + 1 from funext fun i => (hm' i).symm,
          measure_observe_succ]
      have hmeas : Measurable (fun x => ENNReal.ofReal (weight (t 0 - x) n)) := by
        unfold weight
        fun_prop
      calc
        _ = ∫⁻ x in Icc 0 (t 0), C * ENNReal.ofReal (weight (t 0 - x) n) ∂E := by
          apply setLIntegral_congr_fun measurableSet_Icc
          intro x hx
          change P (observe (fun i => t i - x) m') = C * ENNReal.ofReal (weight (t 0 - x) n)
          rw [ihN (fun i => t i - x) m'
            (fun i j hij => sub_le_sub_right (ht hij) _)
            (fun i => sub_nonneg.mpr (hx.2.trans (ht (Fin.zero_le i)))) hmon' hhead]
          rw [jointWeight, hC, hhead, mul_comm]
        _ = jointWeight (k + 1) t m := by
          rw [lintegral_const_mul _ hmeas, integrate_weight (h0 0)]
          simp only [jointWeight, hn, C, mul_comm]

private lemma ae_epoch_unbounded :
    ∀ᵐ ω ∂P, ∀ a : ℕ, ∃ n : ℕ, (a : ℝ) < epoch n ω := by
  have hmap : clockMeasure.map (Prod.snd : ClockSpace → (ℕ → ℝ)) = P := by
    unfold clockMeasure poissonGapMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h : ∀ᵐ ω ∂clockMeasure, ∀ a : ℕ, ∃ n : ℕ, (a : ℝ) < epoch n ω.2 := by
    filter_upwards [K1.ae_positive, K1.ae_rho_tendsto] with ω hp ht
    intro a
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht ((a : ℝ) + 1)).exists
    refine ⟨n, lt_of_lt_of_le (by linarith) (hn.trans ?_)⟩
    unfold rho epoch
    exact Finset.sum_le_sum fun i _ =>
      div_le_self (hp.2 i).le (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hmeas : MeasurableSet {ω | ∀ a : ℕ, ∃ n : ℕ, (a : ℝ) < epoch n ω} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_epoch n)
  rw [← hmap, ae_map_iff measurable_snd.aemeasurable hmeas]
  exact h

private lemma count_eq_of_bracket {t : ℝ} {m : ℕ} {ω : ℕ → ℝ}
    (hω : ∀ i, 0 < ω i) (h : ω ∈ bracket t m) : poissonProc ω t = m := by
  have hh : {n : ℕ | 1 ≤ n ∧ epoch n ω ≤ t} = Icc 1 m := by
    ext n
    change (1 ≤ n ∧ epoch n ω ≤ t) ↔ (1 ≤ n ∧ n ≤ m)
    refine and_congr_right fun _ => ⟨?_, fun hn => ((epoch_strictMono hω).monotone hn).trans h.1⟩
    intro hn
    by_contra! hnm
    exact (h.2.trans_le ((epoch_strictMono hω).monotone hnm)).not_ge hn
  change ({n : ℕ | 1 ≤ n ∧ epoch n ω ≤ t}).ncard = m
  rw [hh]
  simp

private lemma ae_count_bracket (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ m, poissonProc ω t = m ↔ ω ∈ bracket t m := by
  classical
  filter_upwards [ae_pos, ae_epoch_unbounded] with ω hω hunbounded
  obtain ⟨a, ha⟩ := exists_nat_gt t
  obtain ⟨n, hn⟩ := hunbounded a
  have hex : ∃ n : ℕ, t < epoch n ω := ⟨n, ha.trans hn⟩
  have hn := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, epoch_zero] at hn
    exact hn.not_ge ht
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hjb : ω ∈ bracket t j := by
    have hmin := Nat.find_min hex (m := j) (by omega)
    exact ⟨le_of_not_gt hmin, by simpa only [hj] using hn⟩
  have hc := count_eq_of_bracket hω hjb
  intro m
  exact ⟨fun h => (hc.symm.trans h) ▸ hjb, count_eq_of_bracket hω⟩

private lemma measure_counts_eq_observe {k : ℕ} (t : Fin k → ℝ) (m : Fin k → ℕ)
    (h0 : ∀ i, 0 ≤ t i) :
    P {ω | ∀ i, poissonProc ω (t i) = m i} = P (observe t m) := by
  apply measure_congr
  filter_upwards [ae_all_iff.mpr fun i => ae_count_bracket (t i) (h0 i)] with ω hω
  apply propext
  exact ⟨fun h => mem_observe.mpr fun i => (hω i (m i)).mp (h i),
    fun h i => (hω i (m i)).mpr (mem_observe.mp h i)⟩

/-- The probability of exactly `m` arrivals by the nonnegative time `t`. -/
theorem poissonProc_real_eq {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    poissonGapMeasure.real {ω | poissonProc ω t = m} =
      Real.exp (-t) * t ^ m / m.factorial := by
  let T : Fin 1 → ℝ := fun _ => t
  let M : Fin 1 → ℕ := fun _ => m
  have h := measure_observe T M (fun _ _ _ => le_rfl) (fun _ => ht)
    (fun _ _ _ => le_rfl)
  have he : {ω | ∀ i, poissonProc ω (T i) = M i} = {ω | poissonProc ω t = m} := by
    ext ω
    exact ⟨fun h => h 0, fun h _ => h⟩
  rw [← he, measureReal_def, measure_counts_eq_observe T M (fun _ => ht), h]
  simp only [jointWeight, T, M, mul_one, ENNReal.toReal_ofReal (weight_nonneg ht m)]
  rfl

private lemma measurable_count (t : ℝ) : Measurable (fun ω => poissonProc ω t) := by
  have hpair : Measurable (fun ω : ℕ → ℝ => (ω, t)) := measurable_id.prodMk measurable_const
  have hc := measurable_poissonProc.comp hpair
  simpa only [Function.comp_def] using hc

private lemma map_count_singleton {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ((P).map (fun ω => poissonProc ω t)) {m} = poissonMeasure (Real.toNNReal t) {m} := by
  rw [Measure.map_apply (measurable_count t) (measurableSet_singleton m),
    poissonMeasure_singleton, Real.coe_toNNReal _ ht]
  change P {ω | poissonProc ω t = m} = _
  rw [← poissonProc_real_eq ht m, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The count at a fixed nonnegative time has the Poisson law with parameter that time. -/
theorem hasLaw_poissonProc {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => poissonProc ω t) (poissonMeasure (Real.toNNReal t)) poissonGapMeasure :=
  ⟨(measurable_count t).aemeasurable, Measure.ext_of_singleton (map_count_singleton ht)⟩

private lemma jointWeight_factors {k : ℕ} (t : Fin (k + 1) → ℝ) (m : Fin (k + 1) → ℕ)
    (hm : Monotone m) :
    jointWeight (k + 1) t m = ENNReal.ofReal (weight (t 0) (m 0)) *
      ∏ i : Fin k, ENNReal.ofReal (weight (t i.succ - t i.castSucc) (m i.succ - m i.castSucc)) := by
  induction k with
  | zero => simp [jointWeight]
  | succ k ih =>
    rw [jointWeight, ih _ _
      (fun i j hij => Nat.sub_le_sub_right (hm (Fin.succ_le_succ_iff.mpr hij)) _),
      Fin.prod_univ_succ]
    congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have h : i.castSucc.succ = i.succ.castSucc := rfl
    congr 2
    · change (t i.succ.succ - t 0) - (t i.castSucc.succ - t 0) =
        t i.succ.succ - t i.succ.castSucc
      rw [h]
      ring
    · change (m i.succ.succ - m 0) - (m i.castSucc.succ - m 0) =
        m i.succ.succ - m i.succ.castSucc
      rw [h]
      have hle := hm (Fin.zero_le i.succ.castSucc)
      omega

/-- At `k + 1` ordered observation times, the joint mass factors into Poisson masses
for the initial count and each successive increment. -/
theorem poissonProc_fdd {k : ℕ} (t : Fin (k + 1) → ℝ) (m : Fin (k + 1) → ℕ)
    (h0 : 0 ≤ t 0) (ht : Monotone t) (hm : Monotone m) :
    poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = m i} =
      (Real.exp (-t 0) * (t 0) ^ (m 0) / (m 0).factorial) *
        ∏ i : Fin k, (Real.exp (-(t i.succ - t i.castSucc)) *
          (t i.succ - t i.castSucc) ^ (m i.succ - m i.castSucc) /
            (m i.succ - m i.castSucc).factorial) := by
  have hnonneg (i : Fin (k + 1)) : 0 ≤ t i := h0.trans (ht (Fin.zero_le i))
  have hdiff (i : Fin k) : 0 ≤ t i.succ - t i.castSucc :=
    sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))
  rw [measureReal_def, measure_counts_eq_observe t m hnonneg,
    measure_observe t m ht hnonneg hm, jointWeight_factors t m hm,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => weight_nonneg (hdiff i) _),
    ← ENNReal.ofReal_mul (weight_nonneg h0 _),
    ENNReal.toReal_ofReal (mul_nonneg (weight_nonneg h0 _)
      (Finset.prod_nonneg fun i _ => weight_nonneg (hdiff i) _))]
  rfl

/-- An empty collection of Poisson observations has probability one. -/
theorem poissonProc_fdd_empty (t : Fin 0 → ℝ) (m : Fin 0 → ℕ) :
    poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = m i} = 1 := by
  simp [measureReal_def]

/-- A decreasing count vector at ordered nonnegative times has zero probability. -/
theorem poissonProc_fdd_of_not_monotone {k : ℕ} (t : Fin k → ℝ) (m : Fin k → ℕ)
    (h0 : ∀ i, 0 ≤ t i) (ht : Monotone t) (hm : ¬ Monotone m) :
    poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = m i} = 0 := by
  rw [measureReal_def, measure_counts_eq_observe t m h0]
  have hnull : (observe t m)ᶜ ∈ ae P := by
    filter_upwards [ae_pos] with ω hω
    intro h
    apply hm
    intro i j hij
    by_contra! hji
    have hi := mem_observe.mp h i
    have hj := mem_observe.mp h j
    exact (hj.2.trans_le (((epoch_strictMono hω).monotone hji).trans
      (hi.1.trans (ht hij)))).false
  have hz : P (observe t m) = 0 := by simpa only [mem_ae_iff, compl_compl] using hnull
  rw [hz, ENNReal.toReal_zero]

/-- The joint law on `Fin k`. Prepending zero to the time and count vectors gives
the consecutive differences, including the first increment. -/
theorem poissonProc_fdd_fin {k : ℕ} (t : Fin k → ℝ) (m : Fin k → ℕ)
    (h0 : ∀ i, 0 ≤ t i) (ht : Monotone t) (hm : Monotone m) :
    poissonGapMeasure.real {ω | ∀ i, poissonProc ω (t i) = m i} =
      ∏ i : Fin k,
        let a := Fin.cons (α := fun _ => ℝ) 0 t
        let b := Fin.cons (α := fun _ => ℕ) 0 m
        let dt := a i.succ - a i.castSucc
        let dm := b i.succ - b i.castSucc
        Real.exp (-dt) * dt ^ dm / dm.factorial := by
  dsimp only
  cases k with
  | zero => simp [measureReal_def]
  | succ k =>
    rw [poissonProc_fdd t m (h0 0) ht hm, Fin.prod_univ_succ]
    have hi (i : Fin k) : i.succ.castSucc = i.castSucc.succ := rfl
    simp only [hi, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, sub_zero, Nat.sub_zero]

private lemma poisson_exp_moment (s : ℝ≥0) (q : ℝ) :
    Integrable (fun n : ℕ => Real.exp (q * n)) (poissonMeasure s) ∧
      ∫ n : ℕ, Real.exp (q * n) ∂poissonMeasure s =
        Real.exp ((s : ℝ) * (Real.exp q - 1)) := by
  let a : ℝ≥0 := s * ⟨Real.exp q, (Real.exp_pos _).le⟩
  let b := Real.exp ((s : ℝ) * (Real.exp q - 1))
  have hs : HasSum (fun n : ℕ => weight (s : ℝ) n * Real.exp (q * n)) b := by
    have h := (hasSum_one_poissonMeasure a).mul_left b
    rw [mul_one] at h
    convert h using 1
    funext n
    change weight (s : ℝ) n * Real.exp (q * n) = b * weight (a : ℝ) n
    have ha : (a : ℝ) = (s : ℝ) * Real.exp q := rfl
    rw [mul_comm q, Real.exp_nat_mul, weight, weight, ha, mul_pow]
    unfold b
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, show (s : ℝ) * (Real.exp q - 1) +
      -((s : ℝ) * Real.exp q) = -(s : ℝ) by ring]
    ring
  have hi : Integrable (fun n : ℕ => Real.exp (q * n)) (poissonMeasure s) := by
    rw [integrable_poissonMeasure_iff]
    simpa only [Real.norm_eq_abs, Real.abs_exp, weight] using hs.summable
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique hs⟩

private lemma one_add_rpow_le (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (1 + s) ^ r ≤ (2 : ℝ) ^ r * (1 + s ^ r) := by
  by_cases h : s ≤ 1
  · have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + s)
      (show 1 + s ≤ 2 by linarith) hr
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hs r]))
  · have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + s)
      (show 1 + s ≤ 2 * s by linarith [le_of_not_ge h]) hr
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The shifted positive real moments of a Poisson variable are finite and have
a bound uniform in the Poisson parameter. -/
theorem poissonMeasure_shifted_moment (r : ℝ) (hr : 0 < r) :
    ∃ c > 0, ∀ s : ℝ≥0,
      Integrable (fun n : ℕ => (1 + (n : ℝ)) ^ r) (poissonMeasure s) ∧
        ∫ n, (1 + (n : ℝ)) ^ r ∂poissonMeasure s ≤ c * (1 + (s : ℝ) ^ r) := by
  refine ⟨r ^ r * (2 : ℝ) ^ r * Real.exp 3, by positivity, ?_⟩
  intro s
  let q : ℝ := 1 / (1 + (s : ℝ))
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [s.coe_nonneg])
  have hsq : (s : ℝ) * q ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have he : Real.exp q - 1 ≤ 2 * q := by
    have hh := Real.abs_exp_sub_one_le (x := q) (by rwa [abs_of_pos hq])
    exact (le_abs_self _).trans (by simpa only [abs_of_pos hq] using hh)
  have hbound : q + (s : ℝ) * (Real.exp q - 1) ≤ 3 := by
    have hh := mul_le_mul_of_nonneg_left he s.coe_nonneg
    linarith
  let C := (r / q) ^ r * Real.exp q
  have hpoint (n : ℕ) : (1 + (n : ℝ)) ^ r ≤ C * Real.exp (q * n) := by
    have hh := rpow_abs_le_mul_max_exp_of_pos (1 + (n : ℝ)) hr.le hq
    have hpos : 0 ≤ q * (1 + (n : ℝ)) := by positivity
    rw [abs_of_nonneg (by positivity), max_eq_left (Real.exp_le_exp.mpr (by linarith)),
      mul_add, mul_one, Real.exp_add, ← mul_assoc] at hh
    exact hh
  obtain ⟨hi, hI⟩ := poisson_exp_moment s q
  have hdom := hi.const_mul C
  have htarget : Integrable (fun n : ℕ => (1 + (n : ℝ)) ^ r) (poissonMeasure s) :=
    hdom.mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun n => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + (n : ℝ)) ^ r)]
          using hpoint n)
  refine ⟨htarget, (integral_mono htarget hdom hpoint).trans ?_⟩
  rw [integral_const_mul, hI]
  have hq' : r / q = r * (1 + (s : ℝ)) := by simp [q]
  unfold C
  rw [mul_assoc, ← Real.exp_add, hq', Real.mul_rpow hr.le (by positivity)]
  calc
    _ ≤ r ^ r * (1 + (s : ℝ)) ^ r * Real.exp 3 := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (by positivity)
    _ ≤ _ := by
      have hh := one_add_rpow_le (s : ℝ) r s.coe_nonneg hr.le
      calc
        _ ≤ r ^ r * ((2 : ℝ) ^ r * (1 + (s : ℝ) ^ r)) * Real.exp 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
        _ = _ := by ring

/-- The same uniform shifted-moment bound for the renewal count on the gap space. -/
theorem poissonProc_shifted_moment (r : ℝ) (hr : 0 < r) :
    ∃ c > 0, ∀ s : ℝ, 0 ≤ s →
      Integrable (fun ω => (1 + (poissonProc ω s : ℝ)) ^ r) poissonGapMeasure ∧
        ∫ ω, (1 + (poissonProc ω s : ℝ)) ^ r ∂poissonGapMeasure ≤ c * (1 + s ^ r) := by
  obtain ⟨c, hc, h⟩ := poissonMeasure_shifted_moment r hr
  refine ⟨c, hc, fun s hs => ?_⟩
  obtain ⟨hi, hI⟩ := h (Real.toNNReal s)
  have hlaw := hasLaw_poissonProc hs
  refine ⟨hlaw.integrable_comp hi, ?_⟩
  rw [show (fun ω => (1 + (poissonProc ω s : ℝ)) ^ r) =
    (fun n : ℕ => (1 + (n : ℝ)) ^ r) ∘ (fun ω => poissonProc ω s) from rfl,
    hlaw.integral_comp hi.aestronglyMeasurable]
  simpa only [Real.coe_toNNReal _ hs] using hI

end ChaseEscape.Renewal
