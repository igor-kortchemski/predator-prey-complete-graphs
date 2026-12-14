module

public import ChaseEscape.Clocks.Streams
public import ChaseEscape.Yule.Kendall

/-! The residual law of competing exponential clocks. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ChaseEscape.K3

local notation "E" => expMeasure 1
local instance : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos

private lemma exp_tail (t : ℝ) :
    E (Ioi t) = ENNReal.ofReal (Real.exp (-max 0 t)) := by
  have hc := cdf_expMeasure_eq (r := 1) one_pos t
  rw [cdf_eq_real] at hc
  have h := measureReal_add_measureReal_compl (μ := E) (measurableSet_Iic (a := t))
  simp only [compl_Iic, measureReal_def, measure_univ, ENNReal.toReal_one] at h
  change (E).real (Iic t) + (E).real (Ioi t) = 1 at h
  have he : (E).real (Ioi t) = Real.exp (-max 0 t) := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
      simp only [ite_eq_left ht, one_mul] at hc
      linarith
    · rw [max_eq_left (le_of_not_ge ht), neg_zero, Real.exp_zero]
      rw [ite_eq_right ht] at hc
      linarith
  rw [← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma exp_nonneg : ∀ᵐ x ∂E, 0 ≤ x := by
  rw [ae_iff]
  change E {x | ¬ 0 ≤ x} = 0
  rw [show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; exact not_le]
  change (volume.withDensity (exponentialPDF 1)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio, lintegral_exponentialPDF_of_nonpos le_rfl]

private lemma laplace {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(q * x))) ∂E =
      ENNReal.ofReal (1 / (1 + q)) := by
  change ∫⁻ x, ENNReal.ofReal (Real.exp (-(q * x))) ∂(volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold exponentialPDF; fun_prop) (by fun_prop)]
  have hr : 0 < 1 + q := by positivity
  calc
    _ = ∫⁻ x, ENNReal.ofReal (1 / (1 + q)) * exponentialPDF (1 + q) x := by
      apply lintegral_congr
      intro x
      by_cases hx : 0 ≤ x
      · simp only [Pi.mul_apply, exponentialPDF_of_nonneg hx, one_mul,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 + q))]
        congr 1
        rw [← mul_assoc, one_div, inv_mul_cancel₀ hr.ne', one_mul, ← Real.exp_add]
        congr 1
        ring
      · simp [Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge hx)]
    _ = _ := by
      rw [lintegral_const_mul _ (by unfold exponentialPDF; fun_prop),
        lintegral_exponentialPDF_eq_one hr, mul_one]

/-- On the event that the first clock wins, the rescaled residual of the second clock has
unit exponential law multiplied by the probability of the win. Here `q` is the ratio of
the second rate to the first. -/
theorem residual_map {q : ℝ} (hq : 0 ≤ q) :
    (((E).prod E).restrict {z : ℝ × ℝ | q * z.1 < z.2}).map (fun z => z.2 - q * z.1) =
      ENNReal.ofReal (1 / (1 + q)) • E := by
  apply Measure.ext_of_generateFrom_of_iUnion (range (Ioi : ℝ → Set ℝ))
    (fun n : ℕ => Ioi (-(n : ℝ))) (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi
  · exact iUnion_eq_univ_iff.mpr fun x => by
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, neg_lt.mpr hn⟩
  · intro n
    exact mem_range_self _
  · intro n
    exact measure_ne_top _ _
  · rintro _ ⟨t, rfl⟩
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop)), Measure.smul_apply]
    have he : (fun z : ℝ × ℝ => z.2 - q * z.1) ⁻¹' Ioi t ∩ {z | q * z.1 < z.2} =
        {z | q * z.1 + max 0 t < z.2} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, add_max, add_zero, max_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [he, Measure.prod_apply (measurableSet_lt (by fun_prop) (by fun_prop))]
    change (∫⁻ x, E (Ioi (q * x + max 0 t)) ∂E) = _
    simp_rw [exp_tail]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (-(q * x))) *
          ENNReal.ofReal (Real.exp (-max 0 t)) ∂E := by
        apply lintegral_congr_ae
        filter_upwards [exp_nonneg] with x hx
        rw [max_eq_right (by positivity : 0 ≤ q * x + max 0 t), neg_add, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ = _ := by rw [lintegral_mul_const _ (by fun_prop), laplace hq]; rfl

private abbrev Stream := ℕ → ℝ
private noncomputable abbrev streamLaw : Measure Stream := Measure.infinitePi fun _ => E

/-- Drop the first clock in a stream. -/
def tail (x : ℕ → ℝ) (n : ℕ) : ℝ := x (n + 1)

/-- Prepend a clock to a stream. -/
def cons (v : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => x n

@[fun_prop] private lemma measurable_tail : Measurable tail :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)

@[fun_prop] private lemma measurable_cons : Measurable (fun z : ℝ × Stream => cons z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private lemma split_stream :
    MeasurePreserving (fun x : Stream => (x 0, tail x)) streamLaw ((E).prod streamLaw) := by
  refine ⟨by fun_prop, ?_⟩
  have hi : iIndepFun (fun n (x : Stream) => x n) streamLaw :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hdis : Disjoint ({0} : Set ℕ) (range Nat.succ) := by simp
  have hind := hi.indepFun_set _ _ hdis (fun n => measurable_pi_apply n)
  have hind' : IndepFun (fun x : Stream => x 0) tail streamLaw :=
    hind.comp (measurable_pi_apply (⟨0, mem_singleton _⟩ : ({0} : Set ℕ)))
      (measurable_pi_iff.mpr fun n : ℕ => measurable_pi_apply
        (⟨Nat.succ n, mem_range_self n⟩ : range Nat.succ))
  have ht : HasLaw tail streamLaw streamLaw :=
    (hi.precomp Nat.succ_injective).hasLaw_infinitePi
      (fun n => ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩)
      measurable_tail.aemeasurable
  rw [hind'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable measurable_tail.aemeasurable,
    ht.map_eq, Measure.infinitePi_map_eval]

private lemma cons_stream :
    MeasurePreserving (fun z : ℝ × Stream => cons z.1 z.2) ((E).prod streamLaw) streamLaw := by
  refine ⟨measurable_cons, ?_⟩
  rw [← split_stream.map_eq, Measure.map_map measurable_cons split_stream.measurable,
    show (fun z : ℝ × Stream => cons z.1 z.2) ∘ (fun x : Stream => (x 0, tail x)) = id by
      funext x n
      cases n <;> rfl, Measure.map_id]

private lemma shuffle {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : (α × β) × (γ × δ) => ((z.1.1, z.2.1), z.1.2, z.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have hbc : MeasurePreserving (fun z : β × (γ × δ) => (z.2.1, z.1, z.2.2))
      (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (measurePreserving_prodAssoc c b d).comp
      ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)) |>.comp
        ((measurePreserving_prodAssoc b c d).symm)
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod hbc).comp (measurePreserving_prodAssoc a b (c.prod d)))

private def splitHeads (ω : ClockSpace) : (ℝ × ℝ) × ClockSpace :=
  ((ω.1 0, ω.2 0), tail ω.1, tail ω.2)

private lemma split_heads :
    MeasurePreserving splitHeads clockMeasure (((E).prod E).prod clockMeasure) :=
  (shuffle E streamLaw E streamLaw).comp (split_stream.prod split_stream)

private def packRight (z : ℝ × ClockSpace) : ClockSpace :=
  (z.2.1, cons z.1 z.2.2)

private lemma pack_right :
    MeasurePreserving packRight ((E).prod clockMeasure) clockMeasure := by
  have h : MeasurePreserving (fun z : ℝ × (Stream × Stream) => (z.2.1, z.1, z.2.2))
      ((E).prod clockMeasure) (streamLaw.prod ((E).prod streamLaw)) :=
    (measurePreserving_prodAssoc streamLaw E streamLaw).comp
      ((Measure.measurePreserving_swap (μ := E) (ν := streamLaw)).prod (MeasurePreserving.id streamLaw))
        |>.comp ((measurePreserving_prodAssoc E streamLaw streamLaw).symm)
  exact ((MeasurePreserving.id streamLaw).prod cons_stream).comp h

/-- After a first-stream win, discard the winning head and replace the losing head by its
residual in units of its own rate. -/
def advanceLeft (q : ℝ) (ω : ClockSpace) : ClockSpace :=
  (tail ω.1, cons (ω.2 0 - q * ω.1 0) (tail ω.2))

/-- The residual-clock update on a first-stream win is measurable. -/
@[fun_prop] theorem measurable_advanceLeft (q : ℝ) : Measurable (advanceLeft q) := by
  change Measurable (packRight ∘ Prod.map (fun z : ℝ × ℝ => z.2 - q * z.1) id ∘ splitHeads)
  exact pack_right.measurable.comp ((by fun_prop : Measurable
    (Prod.map (fun z : ℝ × ℝ => z.2 - q * z.1) (id : ClockSpace → ClockSpace))).comp
      split_heads.measurable)

/-- On a first-stream win the updated streams are again independent unit exponential streams,
with the measure scaled by the probability of the win. -/
theorem advanceLeft_map {q : ℝ} (hq : 0 ≤ q) :
    (clockMeasure.restrict {ω | q * ω.1 0 < ω.2 0}).map (advanceLeft q) =
      ENNReal.ofReal (1 / (1 + q)) • clockMeasure := by
  let A : Set (ℝ × ℝ) := {z | q * z.1 < z.2}
  let f : ℝ × ℝ → ℝ := fun z => z.2 - q * z.1
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hf : Measurable f := by fun_prop
  have hs : (clockMeasure.restrict {ω | q * ω.1 0 < ω.2 0}).map splitHeads =
      (((E).prod E).restrict A).prod clockMeasure := by
    rw [Measure.restrict_prod_eq_prod_univ, ← split_heads.map_eq,
      Measure.restrict_map split_heads.measurable (hA.prod MeasurableSet.univ)]
    congr 2
    ext ω
    simp [A, splitHeads]
  change (clockMeasure.restrict _).map (packRight ∘ Prod.map f id ∘ splitHeads) = _
  rw [← Measure.map_map pack_right.measurable
      ((hf.prodMap measurable_id).comp split_heads.measurable),
    ← Measure.map_map (hf.prodMap measurable_id) split_heads.measurable, hs,
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, residual_map hq,
    Measure.prod_smul_left, Measure.map_smul _ pack_right.measurable.aemeasurable,
    pack_right.map_eq]

/-- After a second-stream win, discard the winning head and retain the normalized residual
of the first stream. -/
def advanceRight (q : ℝ) (ω : ClockSpace) : ClockSpace :=
  (cons (ω.1 0 - q * ω.2 0) (tail ω.1), tail ω.2)

/-- The residual-clock update on a second-stream win is measurable. -/
@[fun_prop] theorem measurable_advanceRight (q : ℝ) : Measurable (advanceRight q) :=
  measurable_swap.comp ((measurable_advanceLeft q).comp measurable_swap)

private lemma swap_clocks : MeasurePreserving Prod.swap clockMeasure clockMeasure :=
  Measure.measurePreserving_swap (μ := streamLaw) (ν := streamLaw)

private lemma no_tie (q : ℝ) : ∀ᵐ ω ∂clockMeasure, q * ω.2 0 ≠ ω.1 0 := by
  let A : Set (ℝ × ℝ) := {z | q * z.2 = z.1}
  have hA : MeasurableSet A := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [ae_iff]
  rw [show {ω : ClockSpace | ¬ q * ω.2 0 ≠ ω.1 0} = splitHeads ⁻¹' (A ×ˢ univ) by
    ext ω
    simp [A, splitHeads]]
  rw [← Measure.map_apply split_heads.measurable (hA.prod MeasurableSet.univ),
    split_heads.map_eq, Measure.prod_prod, Measure.prod_apply_symm hA]
  have hs (y : ℝ) : E ((fun x => (x, y)) ⁻¹' A) = 0 := by
    change E {x | q * y = x} = 0
    rw [show {x : ℝ | q * y = x} = {q * y} by ext x; exact eq_comm]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  simp_rw [hs, lintegral_zero, zero_mul]

/-- On a second-stream win the updated streams are again independent unit exponential streams.
The weak inequality implements the merge's tie-breaking rule. -/
theorem advanceRight_map {q : ℝ} (hq : 0 ≤ q) :
    (clockMeasure.restrict {ω | q * ω.2 0 ≤ ω.1 0}).map (advanceRight q) =
      ENNReal.ofReal (1 / (1 + q)) • clockMeasure := by
  have he : {ω : ClockSpace | q * ω.2 0 ≤ ω.1 0} =ᵐ[clockMeasure]
      Prod.swap ⁻¹' {ω | q * ω.1 0 < ω.2 0} := by
    filter_upwards [no_tie q] with ω hω
    exact propext (le_iff_lt_or_eq.trans (or_iff_left hω))
  rw [Measure.restrict_congr_set he]
  change (clockMeasure.restrict _).map (Prod.swap ∘ advanceLeft q ∘ Prod.swap) = _
  rw [← Measure.map_map measurable_swap ((measurable_advanceLeft q).comp measurable_swap),
    ← Measure.map_map (measurable_advanceLeft q) measurable_swap,
    ← Measure.restrict_map measurable_swap (measurableSet_lt
      (by fun_prop : Measurable (fun ω : ClockSpace => q * ω.1 0)) (by fun_prop)),
    swap_clocks.map_eq, advanceLeft_map hq, Measure.map_smul _ measurable_swap.aemeasurable,
    swap_clocks.map_eq]

private lemma scale_map {c : ℝ} (hc : 0 < c) : (E).map (fun x => x / c) = expMeasure c := by
  have := isProbabilityMeasure_expMeasure hc
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have he : (fun x : ℝ => x / c) ⁻¹' Iic t = Iic (c * t) := by
    ext x
    change x / c ≤ t ↔ x ≤ c * t
    rw [div_le_iff₀ hc, mul_comm t]
  rw [he, ← ENNReal.ofReal_toReal (measure_ne_top E (Iic (c * t))),
    ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure c) (Iic t))]
  congr 1
  change (E).real (Iic (c * t)) = (expMeasure c).real (Iic t)
  rw [← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hc, one_mul]
  simp [mul_nonneg_iff_of_pos_left hc]

private noncomputable def epoch (c : ℝ) (n : ℕ) (x : Stream) : ℝ :=
  ∑ i ∈ Finset.range n, x i / (c * ((i : ℝ) + 1))

@[fun_prop] private lemma measurable_epoch (c : ℝ) (n : ℕ) : Measurable (epoch c n) := by
  unfold epoch
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).div_const _

private lemma epoch_cdf {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    streamLaw.real {x | epoch c n x ≤ t} = (1 - Real.exp (-(c * t))) ^ n := by
  let G (x : Stream) (i : ℕ) := x i / (c * ((i : ℝ) + 1))
  let F (x : Stream) (j : ℕ) := ∑ i ∈ Finset.range j, x i
  have hG (i : ℕ) : Measurable fun x => G x i := (measurable_pi_apply i).div_const _
  have hF : Measurable (fun x => F x n) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hi : iIndepFun (fun i (x : Stream) => x i) streamLaw :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hl (i : ℕ) : HasLaw (fun x => G x i) (expMeasure (c * ((i : ℝ) + 1))) streamLaw := by
    refine ⟨(hG i).aemeasurable, ?_⟩
    change streamLaw.map ((fun x => x / (c * ((i : ℝ) + 1))) ∘ fun x => x i) = _
    have hs : Measurable (fun x : ℝ => x / (c * ((i : ℝ) + 1))) := by fun_prop
    have hi' : Measurable (fun x : Stream => x i) := measurable_pi_apply i
    rw [← Measure.map_map hs hi', Measure.infinitePi_map_eval, scale_map (by positivity)]
  have hg := (hi.comp (fun i x => x / (c * ((i : ℝ) + 1))) (fun _ => by fun_prop)).hasLaw_infinitePi
    hl (measurable_pi_iff.mpr hG).aemeasurable
  have hmap : streamLaw.map (epoch c n) = Y3.P.map (Y3.Jyule c n) := by
    change streamLaw.map ((fun x => F x n) ∘ G) =
      Y3.P.map ((fun x : Stream => x n) ∘ (fun ω j => Y3.Jyule c j ω))
    rw [← Measure.map_map hF (measurable_pi_iff.mpr hG),
      ← Measure.map_map (measurable_pi_apply n) (measurable_pi_iff.mpr (Y3.measurable_Jyule c)),
      hg.map_eq, (Y3.hasLaw_epochs hc).map_eq,
      Measure.map_map (measurable_pi_apply n)
        (measurable_pi_iff.mpr (fun n => Finset.measurable_sum _ fun i _ => measurable_pi_apply i))]
    rfl
  change streamLaw.real (epoch c n ⁻¹' Iic t) = _
  rw [← map_measureReal_apply (measurable_epoch c n) measurableSet_Iic, hmap,
    map_measureReal_apply (Y3.measurable_Jyule c n) measurableSet_Iic]
  exact Y3.Jyule_cdf hc n ht

/-- The nth birth epoch has the unit-rate Yule epoch distribution. -/
theorem rho_cdf (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clockMeasure.real {ω | rho n ω ≤ t} = (1 - Real.exp (-t)) ^ n := by
  have h : MeasurePreserving (Prod.snd : ClockSpace → Stream) clockMeasure streamLaw :=
    ⟨measurable_snd, by simp [clockMeasure, Measure.map_snd_prod]⟩
  have he : rho n = epoch 1 n ∘ Prod.snd := by
    funext ω
    simp [epoch, rho, Function.comp_apply]
  rw [he]
  change clockMeasure.real (Prod.snd ⁻¹' (epoch 1 n ⁻¹' Iic t)) = _
  rw [← map_measureReal_apply measurable_snd (measurableSet_Iic.preimage (measurable_epoch 1 n)),
    h.map_eq]
  change streamLaw.real {x | epoch 1 n x ≤ t} = _
  simpa only [one_mul] using epoch_cdf one_pos n ht

/-- The final death epoch has the law of the maximum of N independent rate-λ lifetimes. -/
theorem sigma_full_cdf {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clockMeasure.real {ω | sigma lam N N ω ≤ t} = (1 - Real.exp (-(lam * t))) ^ N := by
  have h : MeasurePreserving (Prod.fst : ClockSpace → Stream) clockMeasure streamLaw :=
    ⟨measurable_fst, by simp [clockMeasure, Measure.map_fst_prod]⟩
  have he : sigma lam N N = epoch lam N ∘ Prod.fst := by
    funext ω
    simp [epoch, sigma, Nat.Ico_zero_eq_range, Function.comp_apply]
  rw [he]
  change clockMeasure.real (Prod.fst ⁻¹' (epoch lam N ⁻¹' Iic t)) = _
  rw [← map_measureReal_apply measurable_fst (measurableSet_Iic.preimage (measurable_epoch lam N)),
    h.map_eq]
  exact epoch_cdf hlam N ht

private lemma exp_closed_tail (t : ℝ) :
    E (Ici t) = ENNReal.ofReal (Real.exp (-max 0 t)) := by
  have hz : E {t} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton _)
  rw [← measure_congr (Ioi_ae_eq_Ici' hz), exp_tail]

private lemma normalized_epoch_law {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    {T : ClockSpace → ℝ} (hm : Measurable T)
    (hT : ∀ t ≥ 0, clockMeasure.real {ω | T ω ≤ t} = (1 - Real.exp (-(c * t))) ^ n) :
    HasLaw (fun ω => Real.exp (-(c * T ω)))
      ((E).map (fun x => 1 - Real.exp (-(x / (n : ℝ))))) clockMeasure := by
  let f (ω : ClockSpace) := Real.exp (-(c * T ω))
  let g (x : ℝ) := 1 - Real.exp (-(x / (n : ℝ)))
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  refine ⟨hf.aemeasurable, Measure.ext_of_Ici _ _ ?_⟩
  intro y
  rw [Measure.map_apply hf measurableSet_Ici, Measure.map_apply hg measurableSet_Ici]
  have hfprob (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :
      clockMeasure (f ⁻¹' Ici y) = ENNReal.ofReal ((1 - y) ^ n) := by
    have hlog : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.le hy')
    have he : f ⁻¹' Ici y = {ω | T ω ≤ -Real.log y / c} := by
      ext ω
      change y ≤ Real.exp (-(c * T ω)) ↔ T ω ≤ -Real.log y / c
      rw [← Real.log_le_iff_le_exp hy, le_div_iff₀ hc, mul_comm (T ω)]
      constructor <;> intro h <;> linarith only [h]
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal (clockMeasure.real {ω | T ω ≤ -Real.log y / c}) = _
    rw [hT _ (div_nonneg hlog hc.le), ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne', neg_neg, Real.exp_log hy]
  by_cases hy : y ≤ 0
  · have h₁ : f ⁻¹' Ici y = univ := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hy.trans (Real.exp_pos _).le
    have h₂ : g ⁻¹' Ici y =ᵐ[E] univ := by
      filter_upwards [exp_nonneg] with x hx
      have hh : Real.exp (-(x / (n : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx (by positivity)))
      exact propext (iff_true_intro (hy.trans (sub_nonneg.mpr hh)))
    rw [h₁, measure_congr h₂, measure_univ, measure_univ]
  by_cases hy' : y < 1
  · have hz : 0 < 1 - y := sub_pos.mpr hy'
    have hlog : 0 ≤ -Real.log (1 - y) :=
      neg_nonneg.mpr (Real.log_nonpos hz.le (by linarith))
    have hcast : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have he : g ⁻¹' Ici y = Ici (-(n : ℝ) * Real.log (1 - y)) := by
      ext x
      change y ≤ 1 - Real.exp (-(x / (n : ℝ))) ↔ -(n : ℝ) * Real.log (1 - y) ≤ x
      rw [le_sub_comm, ← Real.le_log_iff_exp_le hz, neg_le, le_div_iff₀ hcast]
      ring_nf
    rw [hfprob y (lt_of_not_ge hy) hy'.le, he, exp_closed_tail,
      max_eq_right (by rw [neg_mul, ← mul_neg]; exact mul_nonneg hcast.le hlog),
      neg_mul, neg_neg, mul_comm, Real.exp_mul, Real.exp_log hz, Real.rpow_natCast]
  · have h₁ : clockMeasure (f ⁻¹' Ici y) = 0 := by
      apply le_antisymm _ bot_le
      calc
        clockMeasure (f ⁻¹' Ici y) ≤ clockMeasure (f ⁻¹' Ici 1) :=
          measure_mono (preimage_mono (Ici_subset_Ici.mpr (le_of_not_gt hy')))
        _ = 0 := by rw [hfprob 1 one_pos le_rfl, sub_self, zero_pow hn.ne', ENNReal.ofReal_zero]
    have h₂ : g ⁻¹' Ici y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hp := Real.exp_pos (-(x / (n : ℝ)))
      change y ≤ 1 - Real.exp (-(x / (n : ℝ))) at hx
      linarith [le_of_not_gt hy']
    rw [h₁, h₂, measure_empty]

/-- At the nth birth epoch, the negative exponential has the law of `1 - exp(-B/n)`
for a unit exponential variable B. -/
theorem exp_neg_rho_hasLaw {n : ℕ} (hn : 0 < n) :
    HasLaw (fun ω => Real.exp (-rho n ω))
      ((E).map (fun x => 1 - Real.exp (-(x / (n : ℝ))))) clockMeasure := by
  simpa only [one_mul] using normalized_epoch_law one_pos hn (K1.measurable_rho n)
    (fun t ht => by simpa only [one_mul] using rho_cdf n ht)

/-- At the last death epoch, the negative exponential has the law of
`(1 - exp(-B/N))^(1/λ)` for a unit exponential variable B. -/
theorem exp_neg_sigma_hasLaw {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 0 < N) :
    HasLaw (fun ω => Real.exp (-sigma lam N N ω))
      ((E).map (fun x => (1 - Real.exp (-(x / (N : ℝ)))) ^ (1 / lam))) clockMeasure := by
  let μ := (E).map (fun x => 1 - Real.exp (-(x / (N : ℝ))))
  let f : ℝ → ℝ := fun x => x ^ (1 / lam)
  have hf : Measurable f := by fun_prop
  have hg : Measurable (fun x : ℝ => 1 - Real.exp (-(x / (N : ℝ)))) := by fun_prop
  have hl := normalized_epoch_law hlam hN (K1.measurable_sigma lam N N)
    (fun _ ht => sigma_full_cdf hlam N ht)
  have h := (hasLaw_map (P := μ) hf.aemeasurable).comp hl
  have he : (fun ω => f (Real.exp (-(lam * sigma lam N N ω)))) =
      fun ω => Real.exp (-sigma lam N N ω) := by
    funext ω
    unfold f
    rw [← Real.exp_mul, one_div, mul_comm lam, neg_mul, mul_assoc,
      mul_inv_cancel₀ hlam.ne', mul_one]
  rw [Measure.map_map hf hg] at h
  have hh : (f ∘ fun ω => Real.exp (-(lam * sigma lam N N ω))) =ᵐ[clockMeasure]
      fun ω => Real.exp (-sigma lam N N ω) := ae_of_all _ fun ω => congrFun he ω
  exact ⟨by fun_prop, (Measure.map_congr hh.symm).trans h.map_eq⟩

end ChaseEscape.K3
