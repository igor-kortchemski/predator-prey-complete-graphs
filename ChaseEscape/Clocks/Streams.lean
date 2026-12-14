module

public import ChaseEscape.Clocks
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-! Independent clocks, measurable jump counts, and regularity of the streams. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace ChaseEscape.K1

private noncomputable abbrev streamLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => expMeasure 1)

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The joint clock law is a probability measure. -/
instance : IsProbabilityMeasure clockMeasure := by
  unfold clockMeasure
  infer_instance

/-- A coordinate of the flattened family, with stream zero denoting deaths. -/
def coordinate (p : Fin 2 × ℕ) (ω : ClockSpace) : ℝ :=
  if p.1 = 0 then ω.1 p.2 else ω.2 p.2

/-- Every clock coordinate is measurable. -/
@[fun_prop] theorem measurable_coordinate (p : Fin 2 × ℕ) : Measurable (coordinate p) := by
  unfold coordinate
  split <;> fun_prop

private theorem hasLaw_stream (a : Fin 2) :
    HasLaw (fun ω : ClockSpace => if a = 0 then ω.1 else ω.2) streamLaw clockMeasure := by
  fin_cases a
  · exact ⟨measurable_fst.aemeasurable, by simp [clockMeasure, Measure.map_fst_prod]⟩
  · exact ⟨measurable_snd.aemeasurable, by simp [clockMeasure, Measure.map_snd_prod]⟩

/-- All the death and birth clocks together form an independent family. -/
theorem iIndepFun_coordinate : iIndepFun coordinate clockMeasure := by
  let X : Fin 2 → ClockSpace → ℕ → ℝ := fun a ω => if a = 0 then ω.1 else ω.2
  have hm (a) : Measurable (X a) := by
    unfold X
    split <;> fun_prop
  have houter : iIndepFun X clockMeasure := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun a => (hm a).aemeasurable)]
    simp_rw [show ∀ a, clockMeasure.map (X a) = streamLaw from
      fun a => (hasLaw_stream a).map_eq]
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℕ → ℝ)
    apply e.map_measurableEquiv_injective
    rw [Measure.map_map e.measurable (measurable_pi_iff.mpr hm),
      (measurePreserving_piFinTwo (μ := fun _ : Fin 2 => streamLaw)).map_eq]
    exact Measure.map_id
  have hinner (a : Fin 2) : iIndepFun (fun m ω => X a ω m) clockMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun m ω => X a ω m)
      (fun m => (measurable_pi_apply m).comp (hm a))]
    change clockMeasure.map (X a) =
      Measure.infinitePi (fun m => clockMeasure.map ((fun x : ℕ → ℝ => x m) ∘ X a))
    have ha : clockMeasure.map (X a) = streamLaw := (hasLaw_stream a).map_eq
    simp_rw [← Measure.map_map (measurable_pi_apply _) (hm a), ha, Measure.infinitePi_map_eval]
  have he : coordinate = fun (p : Fin 2 × ℕ) ω => X p.1 ω p.2 := by
    funext p ω
    simp only [coordinate, X]
    split <;> rfl
  rw [he]
  exact iIndepFun_uncurry' (X := fun a m ω => X a ω m)
    (fun a m => (measurable_pi_apply m).comp (hm a)) houter hinner

/-- Each clock coordinate has the unit-rate exponential law. -/
theorem hasLaw_coordinate (p : Fin 2 × ℕ) :
    HasLaw (coordinate p) (expMeasure 1) clockMeasure :=
  ⟨(measurable_coordinate p).aemeasurable, by
    rw [show coordinate p = (fun x : ℕ → ℝ => x p.2) ∘
      (fun ω : ClockSpace => if p.1 = 0 then ω.1 else ω.2) by
        funext ω; simp only [coordinate, Function.comp_apply]; split <;> rfl]
    have hm : Measurable (fun ω : ClockSpace => if p.1 = 0 then ω.1 else ω.2) := by
      split <;> fun_prop
    rw [← Measure.map_map (measurable_pi_apply _) hm, (hasLaw_stream p.1).map_eq,
      Measure.infinitePi_map_eval]⟩

/-- Clock blocks with disjoint index sets are independent. -/
theorem indepFun_blocks {A B : Finset (Fin 2 × ℕ)} (h : Disjoint A B) :
    IndepFun (fun ω (a : A) => coordinate a ω) (fun ω (b : B) => coordinate b ω) clockMeasure :=
  iIndepFun_coordinate.indepFun_finset A B h measurable_coordinate

/-- The unused coordinates are independent of any disjoint set of observed coordinates.
This applies to full tails as well as finite blocks. -/
theorem indepFun_disjoint_coordinates {A B : Set (Fin 2 × ℕ)} (h : Disjoint A B) :
    IndepFun (fun ω (a : A) => coordinate a ω) (fun ω (b : B) => coordinate b ω) clockMeasure :=
  iIndepFun_coordinate.indepFun_set A B h measurable_coordinate

/-- An injectively selected family of clocks has the corresponding product law. -/
theorem hasLaw_coordinate_family {ι : Type*} {f : ι → Fin 2 × ℕ} (hf : Function.Injective f) :
    HasLaw (fun ω i => coordinate (f i) ω)
      (Measure.infinitePi fun _ : ι => expMeasure 1) clockMeasure :=
  (iIndepFun_coordinate.precomp hf).hasLaw_infinitePi (fun i => hasLaw_coordinate (f i))
    (measurable_pi_iff.mpr (fun i => measurable_coordinate (f i))).aemeasurable

/-- Death jump times are measurable. -/
@[fun_prop] theorem measurable_sigma (lam : ℝ) (N i : ℕ) : Measurable (sigma lam N i) := by
  unfold sigma
  fun_prop

/-- Birth jump times are measurable. -/
@[fun_prop] theorem measurable_rho (i : ℕ) : Measurable (rho i) := by
  unfold rho
  fun_prop

/-- The death count is jointly measurable in time and the clocks. -/
@[fun_prop] theorem measurable_sbar (lam : ℝ) (N : ℕ) :
    Measurable (fun p : ℝ × ClockSpace => sbar lam N p.1 p.2) := by
  classical
  unfold sbar
  apply (measurable_of_countable (Finset.card : Finset ℕ → ℕ)).comp
  rw [measurable_finset_iff_measurable_set, measurable_set_iff]
  intro i
  simp only [Finset.mem_coe, Finset.mem_filter]
  exact measurable_const.and (measurableSet_setOfPred.mp
    (measurableSet_le ((measurable_sigma lam N i).comp measurable_snd) measurable_fst))

/-- The susceptible population is jointly measurable in time and the clocks. -/
@[fun_prop] theorem measurable_sN (lam : ℝ) (N : ℕ) :
    Measurable (fun p : ℝ × ClockSpace => sN lam N p.1 p.2) :=
  measurable_const.sub (measurable_sbar lam N)

/-- The birth population is jointly measurable in time and the clocks. -/
@[fun_prop] theorem measurable_rProc :
    Measurable (fun p : ℝ × ClockSpace => rProc p.1 p.2) := by
  unfold rProc
  refine measurable_const.add (measurable_ncard.comp (measurable_set_iff.mpr fun i => ?_))
  exact measurable_const.and (measurableSet_setOfPred.mp
    (measurableSet_le ((measurable_rho i).comp measurable_snd) measurable_fst))

/-- The transition is jointly measurable in the stream and augmented state. -/
@[fun_prop] theorem measurable_mergeStep (lam : ℝ) (N : ℕ) :
    Measurable (fun p : ClockSpace × (State × ℕ × ℕ) => mergeStep lam N p.1 p.2) := by
  apply measurable_from_prod_countable_left
  rintro ⟨⟨s, i, r⟩, j, k⟩
  by_cases h : s = 0 ∨ i = 0
  · simpa only [mergeStep, ite_eq_left h] using
      (measurable_const (a := ((s, i, r), j, k)) : Measurable (fun _ : ClockSpace => _))
  · simp only [mergeStep, ite_eq_right h]
    exact measurable_const.piecewise
      (measurableSet_lt (measurable_sigma lam N (j + 1)) (measurable_rho (k + 1)))
      measurable_const

/-- The iterated merge with its counters is measurable. -/
theorem measurable_iterate (lam : ℝ) (N n : ℕ) :
    Measurable (fun ω : ClockSpace => (mergeStep lam N ω)^[n] ((N, 1, 1), 0, 0)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (measurable_mergeStep lam N).comp (measurable_id.prodMk ih)

/-- Each state along the padded path is measurable. -/
@[fun_prop] theorem measurable_mergePath (lam : ℝ) (N n : ℕ) :
    Measurable (mergePath lam N n) :=
  measurable_fst.comp (measurable_iterate lam N n)

/-- The terminal state is measurable. -/
@[fun_prop] theorem measurable_mergeFinal (lam : ℝ) (N : ℕ) :
    Measurable (mergeFinal lam N) := measurable_mergePath lam N _

/-- The stopping time is a measurable function of the two streams. -/
@[fun_prop] theorem measurable_stopTime (lam : ℝ) (N : ℕ) :
    Measurable (stopTime lam N) := by
  classical
  let P (ω : ClockSpace) (i : ℕ) := 1 ≤ i ∧ i ≤ N ∧ rho i ω < sigma lam N i ω
  have hm (i) : MeasurableSet {ω | P ω i} :=
    (measurable_const.and (measurable_const.and
      (measurableSet_setOfPred.mp (measurableSet_lt (measurable_rho i) (measurable_sigma lam N i))))).setOf
  let A := {ω | ∃ i, P ω i}
  have hA : MeasurableSet A := by
    simpa only [A, ofPred_exists] using MeasurableSet.iUnion hm
  let b (ω : A) := Nat.find ω.property
  have hb : Measurable b :=
    measurable_find (fun ω : A => ω.property) (fun i => (hm i).preimage measurable_subtype_coe)
  apply measurable_of_restrict_of_restrict_compl hA
  · have hr : Measurable (fun ω : A => rho (b ω) ω.1) :=
      (measurable_from_prod_countable_left (f := fun p : ClockSpace × ℕ => rho p.2 p.1)
        (fun i => measurable_rho i)).comp
        (measurable_subtype_coe.prodMk hb)
    have he : A.domRestrict (stopTime lam N) = fun ω : A => min (sigma lam N N ω.1) (rho (b ω) ω.1) := by
      funext ω
      exact dite_eq_left ω.property
    rw [he]
    exact ((measurable_sigma lam N N).comp measurable_subtype_coe).min hr
  · have he : (Aᶜ).domRestrict (stopTime lam N) = fun ω : (Aᶜ : Set ClockSpace) => sigma lam N N ω.1 := by
      funext ω
      exact dite_eq_right ω.property
    rw [he]
    exact (measurable_sigma lam N N).comp measurable_subtype_coe


private theorem ae_exp_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  rw [ae_iff]
  have he : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [he]
  have h : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
    simp
  simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h

/-- Both coordinate streams are everywhere positive almost surely. -/
theorem ae_positive : ∀ᵐ ω ∂clockMeasure, (∀ m, 0 < ω.1 m) ∧ (∀ k, 0 < ω.2 k) := by
  have h : ∀ᵐ ω ∂clockMeasure, ∀ p, 0 < coordinate p ω := ae_all_iff.2 fun p =>
    ((hasLaw_coordinate p).ae_iff
      (measurableSet_setOfPred.mp (measurableSet_lt measurable_const measurable_id))).2 ae_exp_pos
  filter_upwards [h] with ω hω
  exact ⟨fun m => by simpa [coordinate] using hω (0, m),
    fun k => by simpa [coordinate] using hω (1, k)⟩

/-- The zeroth death jump is at time zero. -/
theorem sigma_zero (lam : ℝ) (N : ℕ) (ω : ClockSpace) : sigma lam N 0 ω = 0 := by
  simp [sigma]

/-- The zeroth birth jump is at time zero. -/
theorem rho_zero (ω : ClockSpace) : rho 0 ω = 0 := by simp [rho]

/-- Successive death epochs differ by the clock at the remaining population. -/
theorem sigma_succ (lam : ℝ) {N j : ℕ} (hj : j < N) (ω : ClockSpace) :
    sigma lam N (j + 1) ω = sigma lam N j ω +
      ω.1 (N - (j + 1)) / (lam * ((N - (j + 1) : ℕ) + 1 : ℝ)) := by
  have he : N - j = N - (j + 1) + 1 := by omega
  unfold sigma
  conv_lhs =>
    rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega : N - (j + 1) < N)]
  rw [Finset.sum_insert (by simp : N - (j + 1) ∉ Finset.Ico (N - (j + 1) + 1) N), ← he, add_comm]

/-- Successive birth epochs differ by the clock at the current birth population. -/
theorem rho_succ (k : ℕ) (ω : ClockSpace) :
    rho (k + 1) ω = rho k ω + ω.2 k / ((k : ℝ) + 1) :=
  Finset.sum_range_succ _ _

/-- Death epochs are strictly ordered up to the last death. -/
theorem sigma_strictMonoOn {lam : ℝ} (hlam : 0 < lam) (N : ℕ) {ω : ClockSpace}
    (hω : ∀ m, 0 < ω.1 m) : StrictMonoOn (fun i => sigma lam N i ω) (Iic N) := by
  intro i hi j hj hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hj' : j < N := by simpa using hj
    change sigma lam N i ω < sigma lam N (j + 1) ω
    rw [sigma_succ lam hj']
    have hp : 0 < ω.1 (N - (j + 1)) / (lam * ((N - (j + 1) : ℕ) + 1 : ℝ)) := div_pos (hω _) (mul_pos hlam (by positivity))
    rcases (Nat.lt_succ_iff.mp hij).lt_or_eq with hij' | rfl
    · exact lt_of_lt_of_le (ih (Nat.le_of_lt hj') hij') (by linarith)
    · linarith

/-- Birth epochs are strictly ordered. -/
theorem rho_strictMono {ω : ClockSpace} (hω : ∀ k, 0 < ω.2 k) :
    StrictMono (fun k => rho k ω) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [rho_succ]
  have hp : 0 < ω.2 k / ((k : ℝ) + 1) := div_pos (hω k) (by positivity)
  linarith

private theorem coordinate_birth (k : ℕ) :
    coordinate (1, k) = fun ω => ω.2 k := by
  funext ω
  simp [coordinate]

private theorem indep_birth : iIndepFun (fun k (ω : ClockSpace) => ω.2 k) clockMeasure := by
  simpa only [coordinate_birth] using
    iIndepFun_coordinate.precomp (g := fun k => ((1 : Fin 2), k))
      (fun _ _ h => congrArg Prod.snd h)

private theorem birth_hasLaw (k : ℕ) : HasLaw (fun ω : ClockSpace => ω.2 k) (expMeasure 1)
    clockMeasure := by
  simpa only [coordinate_birth] using hasLaw_coordinate (1, k)

private theorem exp_singleton (x : ℝ) : expMeasure 1 {x} = 0 := by
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

private theorem ae_prod_avoid {f g : ClockSpace → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g clockMeasure) {p : ℝ × ℝ → Prop} (hp : MeasurableSet {z | p z})
    (hs : ∀ x, ∀ᵐ y ∂clockMeasure.map g, p (x, y)) :
    ∀ᵐ ω ∂clockMeasure, p (f ω, g ω) := by
  have h := hi.hasLaw_prod (μ := clockMeasure.map f) (ν := clockMeasure.map g)
    (⟨hf.aemeasurable, rfl⟩ : HasLaw f (clockMeasure.map f) clockMeasure)
    (⟨hg.aemeasurable, rfl⟩ : HasLaw g (clockMeasure.map g) clockMeasure)
  exact (h.ae_iff (measurableSet_setOfPred.mp hp)).2
    ((Measure.ae_prod_iff_ae_ae hp).2 (ae_of_all _ hs))

private theorem ae_rho_succ_ne (k : ℕ) (a : ℝ) : ∀ᵐ ω ∂clockMeasure, rho (k + 1) ω ≠ a := by
  have hi : IndepFun (rho k) (fun ω : ClockSpace => ω.2 k) clockMeasure := by
    let Y (m : ℕ) (y : ℝ) := if m = k then y else y / ((m : ℝ) + 1)
    have hY (m) : Measurable (Y m) := by unfold Y; split <;> fun_prop
    have H := (indep_birth.comp Y hY).indepFun_finsetSum_of_notMem
      (s := Finset.range k) (i := k) (fun m => (hY m).comp (by fun_prop)) Finset.notMem_range_self
    have he : rho k = ∑ m ∈ Finset.range k, (Y m ∘ fun ω : ClockSpace => ω.2 m) := by
      funext ω
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun m hm => by
        simp [Y, show m ≠ k by have := Finset.mem_range.mp hm; omega]
    have he' : (fun ω : ClockSpace => ω.2 k) = Y k ∘ (fun ω : ClockSpace => ω.2 k) := by
      funext ω
      simp [Y]
    rw [he, he']
    exact H
  simp only [rho_succ]
  apply ae_prod_avoid (measurable_rho k) (by fun_prop) hi
    (p := fun z => z.1 + z.2 / ((k : ℝ) + 1) ≠ a)
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  intro x
  rw [(birth_hasLaw k).map_eq, ae_iff]
  push Not
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  have he : {y : ℝ | x + y / ((k : ℝ) + 1) = a} = {(a - x) * ((k : ℝ) + 1)} := by
    ext y
    simp only [mem_ofPred, mem_singleton_iff]
    rw [← eq_sub_iff_add_eq', div_eq_iff hn]
  rw [he, exp_singleton]

/-- A positive-index birth epoch has a diffuse law. -/
theorem rho_map_singleton {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (clockMeasure.map (rho k)) {a} = 0 := by
  rw [Measure.map_apply (measurable_rho k) (measurableSet_singleton a)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  change clockMeasure {ω | rho (m + 1) ω = a} = 0
  simpa [ae_iff] using ae_rho_succ_ne m a

/-- A death epoch and a positive-index birth epoch coincide only on a null set. -/
theorem ae_sigma_ne_rho (lam : ℝ) (N i : ℕ) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ ω ∂clockMeasure, sigma lam N i ω ≠ rho k ω := by
  have hi : IndepFun (sigma lam N i) (rho k) clockMeasure := by
    exact indepFun_prod (μ := streamLaw) (ν := streamLaw)
      (X := fun x => sigma lam N i (x, 0)) (Y := fun y => rho k (0, y))
      ((measurable_sigma lam N i).comp (by fun_prop))
      ((measurable_rho k).comp (by fun_prop))
  apply ae_prod_avoid (measurable_sigma lam N i) (measurable_rho k) hi
    (p := fun z => z.1 ≠ z.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl
  intro x
  simpa [ae_iff, ne_comm] using rho_map_singleton hk x

private theorem exp_laplace (b : ℝ) (hb : 0 < b) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / b))) ∂expMeasure 1 =
      ENNReal.ofReal (b / (b + 1)) := by
  change ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / b)))
    ∂(volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold exponentialPDF; fun_prop) (by fun_prop)]
  have hc : 0 < b / (b + 1) := by positivity
  have hr : 0 < 1 + 1 / b := by positivity
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (b / (b + 1)) * exponentialPDF (1 + 1 / b) x := by
      apply lintegral_congr
      intro x
      change exponentialPDF 1 x * ENNReal.ofReal (Real.exp (-(x / b))) = _
      by_cases hx : 0 ≤ x
      · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 * Real.exp (-(1 * x))),
          ← ENNReal.ofReal_mul hc.le]
        congr 1
        rw [one_mul, one_mul, ← mul_assoc, show b / (b + 1) * (1 + 1 / b) = 1 by
          field_simp, one_mul, ← Real.exp_add]
        congr 1
        ring
      · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
    _ = _ := by
      rw [lintegral_const_mul _ (by unfold exponentialPDF; fun_prop),
        lintegral_exponentialPDF_eq_one hr, mul_one]

/-- The Laplace transform at one of the birth epoch telescopes. -/
theorem lintegral_exp_neg_rho (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-rho k ω)) ∂clockMeasure =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  let F (i : ℕ) (x : ℝ) := ENNReal.ofReal (Real.exp (-(x / ((i : ℝ) + 1))))
  have hm (i) : Measurable (F i) := by unfold F; fun_prop
  have he (ω : ClockSpace) : ENNReal.ofReal (Real.exp (-rho k ω)) =
      ∏ i ∈ Finset.range k, F i (ω.2 i) := by
    rw [rho, ← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => (Real.exp_pos _).le
  simp_rw [he]
  have hi : iIndepFun (fun i (ω : ClockSpace) => F i (ω.2 i)) clockMeasure :=
    indep_birth.comp F hm
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
    (fun i => (hm i).comp (by fun_prop))]
  have hf (i : ℕ) : ∫⁻ ω, F i (ω.2 i) ∂clockMeasure =
      ENNReal.ofReal (((i : ℝ) + 1) / ((i : ℝ) + 1 + 1)) := by
    rw [← lintegral_map (hm i) (by fun_prop), (birth_hasLaw i).map_eq]
    exact exp_laplace _ (by positivity)
  simp_rw [hf]
  clear he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← ENNReal.ofReal_mul (by positivity), Nat.cast_succ]
    congr 1
    field_simp

/-- The birth stream is nonexplosive almost surely. -/
theorem ae_rho_tendsto : ∀ᵐ ω ∂clockMeasure, Tendsto (fun k => rho k ω) atTop atTop := by
  have hbound (a : ℕ) : ∀ᵐ ω ∂clockMeasure, ∃ k, (a : ℝ) < rho k ω := by
    rw [ae_iff]
    let E := {ω : ClockSpace | ¬ ∃ k, (a : ℝ) < rho k ω}
    let c := ENNReal.ofReal (Real.exp (-(a : ℝ)))
    have hle (k : ℕ) : c * clockMeasure E ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rw [← lintegral_exp_neg_rho]
      refine le_trans ?_ (mul_meas_ge_le_lintegral
        (f := fun ω => ENNReal.ofReal (Real.exp (-rho k ω))) (by fun_prop) c)
      gcongr
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
        (le_of_not_gt (fun h => hω ⟨k, h⟩))))
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have hh : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa only [one_div, ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hh)
    have hz := nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle)
    exact (mul_eq_zero.mp hz).resolve_left (by unfold c; exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  filter_upwards [ae_all_iff.2 hbound, ae_positive] with ω hω hpos
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨a, ha⟩ := exists_nat_gt b
  obtain ⟨k, hk⟩ := hω a
  exact eventually_atTop.2 ⟨k, fun n hn =>
    (ha.trans hk).le.trans ((rho_strictMono hpos.2).monotone hn)⟩

/-- Regularity needed for a pointwise merge at fixed rate and population. -/
structure Good (lam : ℝ) (N : ℕ) (ω : ClockSpace) : Prop where
  death_pos : ∀ m, 0 < ω.1 m
  birth_pos : ∀ k, 0 < ω.2 k
  no_ties : ∀ i k, 0 < k → sigma lam N i ω ≠ rho k ω
  birth_tendsto : Tendsto (fun k => rho k ω) atTop atTop

/-- The regularity conditions define a measurable set. -/
theorem measurableSet_good (lam : ℝ) (N : ℕ) :
    MeasurableSet {ω | Good lam N ω} := by
  have hdiv (ω : ClockSpace) : Tendsto (fun k => rho k ω) atTop atTop ↔
      ∀ a : ℕ, ∃ n : ℕ, ∀ k ≥ n, (a : ℝ) ≤ rho k ω := by
    constructor
    · intro h a
      exact eventually_atTop.mp (tendsto_atTop.mp h a)
    · intro h
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨a, ha⟩ := exists_nat_gt b
      obtain ⟨n, hn⟩ := h a
      exact eventually_atTop.mpr ⟨n, fun k hk => ha.le.trans (hn k hk)⟩
  have he : {ω | Good lam N ω} = {ω : ClockSpace |
      (∀ m, 0 < ω.1 m) ∧ (∀ k, 0 < ω.2 k) ∧
      (∀ i k, 0 < k → sigma lam N i ω ≠ rho k ω) ∧
      ∀ a : ℕ, ∃ n : ℕ, ∀ k ≥ n, (a : ℝ) ≤ rho k ω} := by
    ext ω
    exact ⟨fun h => ⟨h.death_pos, h.birth_pos, h.no_ties, (hdiv ω).mp h.birth_tendsto⟩,
      fun ⟨hd, hb, ht, h⟩ => ⟨hd, hb, ht, (hdiv ω).mpr h⟩⟩
  rw [he, measurableSet_setOfPred]
  refine (Measurable.forall fun m => ?_).and ((Measurable.forall fun k => ?_).and
    ((Measurable.forall fun i => Measurable.forall fun k => measurable_const.imp ?_).and
      (Measurable.forall fun a => Measurable.exists fun n =>
        Measurable.forall fun k => measurable_const.imp ?_)))
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (by fun_prop))
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const (by fun_prop))
  · exact measurableSet_setOfPred.mp
      (measurableSet_eq_fun (measurable_sigma lam N i) (measurable_rho k)).compl
  · exact measurableSet_setOfPred.mp (measurableSet_le measurable_const (measurable_rho k))

/-- The two streams satisfy the pointwise merge conditions almost surely. -/
theorem ae_good (lam : ℝ) (N : ℕ) : ∀ᵐ ω ∂clockMeasure, Good lam N ω := by
  have hn : ∀ᵐ ω ∂clockMeasure, ∀ i k, 0 < k → sigma lam N i ω ≠ rho k ω := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
    by_cases hk : 0 < k
    · filter_upwards [ae_sigma_ne_rho lam N i hk] with ω hω using fun _ => hω
    · exact ae_of_all _ fun _ h => (hk h).elim
  filter_upwards [ae_positive, hn, ae_rho_tendsto] with ω hp ht hd
  exact ⟨hp.1, hp.2, ht, hd⟩

end ChaseEscape.K1
