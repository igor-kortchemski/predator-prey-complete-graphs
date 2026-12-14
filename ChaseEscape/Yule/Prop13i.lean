module

public import ChaseEscape.Yule.Construction
import Mathlib.Probability.Independence.Integration

/-! # The independent exponential gaps of the individual-clock Yule process -/

open MeasureTheory ProbabilityTheory Set MeasurableSpace Filter Topology
open scoped ENNReal

namespace ChaseEscape.Yule

private noncomputable abbrev iidExp (lam : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => expMeasure lam

private lemma expTail {lam : ℝ} (h0 : 0 < lam) (t : ℝ) :
    expMeasure lam (Ioi t) = ENNReal.ofReal (Real.exp (-(lam * max 0 t))) := by
  let := isProbabilityMeasure_expMeasure h0
  have hc := cdf_expMeasure_eq h0 t
  rw [cdf_eq_real] at hc
  have h := measureReal_add_measureReal_compl (μ := expMeasure lam) (measurableSet_Iic (a := t))
  simp only [compl_Iic, measureReal_def, measure_univ, ENNReal.toReal_one] at h
  change (expMeasure lam).real (Iic t) + (expMeasure lam).real (Ioi t) = 1 at h
  have hr : (expMeasure lam).real (Ioi t) = Real.exp (-(lam * max 0 t)) := by
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht]
      rw [ite_eq_left ht] at hc
      linarith
    · rw [max_eq_left (le_of_not_ge ht), mul_zero, neg_zero, Real.exp_zero]
      rw [ite_eq_right ht] at hc
      linarith
  rw [← hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma exp_ae_nonneg {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ x ∂expMeasure lam, 0 ≤ x := by
  let := isProbabilityMeasure_expMeasure h0
  have hp : ∀ᵐ x ∂expMeasure lam, x ∈ Ioi (0 : ℝ) := by
    apply (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr
    rw [expTail h0]
    simp
  exact hp.mono fun x hx => le_of_lt hx

private noncomputable def raceWeight (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(lam * (n : ℝ) * x)))

private lemma measurable_raceWeight (lam : ℝ) (n : ℕ) : Measurable (raceWeight lam n) := by
  unfold raceWeight
  fun_prop

private lemma tilted_exp_rates {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (expMeasure r).withDensity (fun x => ENNReal.ofReal (Real.exp (-(s * x)))) =
      ENNReal.ofReal (r / (r+s)) • expMeasure (r+s) := by
  change (volume.withDensity (exponentialPDF r)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-(s * x)))) =
    ENNReal.ofReal (r / (r+s)) • volume.withDensity (exponentialPDF (r+s))
  have hm (r : ℝ) : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have hw : Measurable fun x => ENNReal.ofReal (Real.exp (-(s * x))) := by fun_prop
  rw [← withDensity_mul volume (hm r) hw, ← withDensity_smul _ (hm (r+s))]
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, exponentialPDF_of_nonneg hx]
    rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ r / (r+s))]
    congr 1
    rw [mul_assoc, ← Real.exp_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    congr 2
    ring
  · simp [Pi.mul_apply, exponentialPDF_of_neg (lt_of_not_ge hx)]

private lemma tilted_exp (lam : ℝ) (h0 : 0 < lam) (n : ℕ) :
    (expMeasure lam).withDensity (raceWeight lam n) =
      ENNReal.ofReal ((n + 1 : ℝ)⁻¹) • expMeasure (lam * (n + 1)) := by
  have hsum : lam + lam * (n : ℝ) = lam * (n + 1) := by ring
  have hratio : lam / (lam * (n + 1)) = ((n : ℝ) + 1)⁻¹ := by
    field_simp
  unfold raceWeight
  simpa only [hsum, hratio] using
    (tilted_exp_rates h0 (mul_nonneg h0.le (Nat.cast_nonneg n)))

private def LeastAt {n : ℕ} (x : Fin (n+1) → ℝ) (i : ℕ) : Prop :=
  ∃ hi : i < n+1, ∀ j, x ⟨i, hi⟩ ≤ x j

private lemma exists_least {n : ℕ} (x : Fin (n+1) → ℝ) : ∃ i, LeastAt x i := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  exact ⟨i.val, i.isLt, fun j => hi j (Finset.mem_univ j)⟩

private noncomputable def winner {n : ℕ} (x : Fin (n+1) → ℝ) : Fin (n+1) := by
  classical
  exact ⟨Nat.find (exists_least x), (Nat.find_spec (exists_least x)).choose⟩

private lemma winner_le {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    x (winner x) ≤ x i := by
  classical
  exact (Nat.find_spec (exists_least x)).choose_spec i

private lemma measurable_winner (n : ℕ) : Measurable (@winner n) := by
  classical
  have hm : Measurable (fun x : Fin (n+1) → ℝ => (winner x).val) := by
    apply measurable_find
    intro i
    by_cases hi : i < n+1
    · have he : {x : Fin (n+1) → ℝ | LeastAt x i} =
          ⋂ j : Fin (n+1), {x | x ⟨i, hi⟩ ≤ x j} := by
        ext x
        simp [LeastAt, hi]
      rw [he]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (measurable_pi_apply (⟨i, hi⟩ : Fin (n+1))) (measurable_pi_apply j)
    · have he : {x : Fin (n+1) → ℝ | LeastAt x i} = ∅ := by
        ext x
        simp [LeastAt, hi]
      rw [he]
      exact .empty
  let toFin (i : ℕ) : Fin (n+1) := if hi : i < n+1 then ⟨i, hi⟩ else 0
  have he : (fun x => toFin (winner x).val) = @winner n := by
    funext x
    simp only [toFin, dite_eq_left (winner x).isLt]
  rw [← he]
  exact (measurable_of_countable toFin).comp hm

private noncomputable def race {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ × (Fin n → ℝ) :=
  (x (winner x), fun j => x ((winner x).succAbove j) - x (winner x))

private lemma measurable_race (n : ℕ) : Measurable (@race n) := by
  have h : Measurable (fun p : (Fin (n+1) → ℝ) × Fin (n+1) =>
      (p.1 p.2, fun j : Fin n => p.1 (p.2.succAbove j) - p.1 p.2)) :=
    measurable_from_prod_countable_left fun i => (measurable_pi_apply i).prodMk
      (measurable_pi_iff.mpr fun j => (measurable_pi_apply (i.succAbove j)).fun_sub
        (measurable_pi_apply i))
  exact h.comp (measurable_id.prodMk (measurable_winner n))

private def strictSector {n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
  {x | ∀ j : Fin n, x i < x (i.succAbove j)}

private lemma measurable_strictSector {n : ℕ} (i : Fin (n+1)) : MeasurableSet (strictSector i) := by
  have he : strictSector i = ⋂ j : Fin n, {x | x i < x (i.succAbove j)} := by
    ext x
    simp [strictSector]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply i)
    (measurable_pi_apply (i.succAbove j))

private lemma winner_eq_of_strict {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin (n+1))
    (hi : x ∈ strictSector i) : winner x = i := by
  by_contra hn
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hn
  exact (not_lt_of_ge (winner_le x i)) (hj ▸ hi j)

private lemma product_tails {lam : ℝ} (h0 : 0 < lam) (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (a : Fin n → ℝ) :
    (∏ j, expMeasure lam (Ioi (x + max 0 (a j)))) =
      (∏ j, expMeasure lam (Ioi (a j))) * raceWeight lam n x := by
  simp_rw [expTail h0, max_eq_right (add_nonneg hx (le_max_left 0 _)),
    mul_add, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hw : (∏ _ : Fin n, ENNReal.ofReal (Real.exp (-(lam * x)))) = raceWeight lam n x := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, raceWeight]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 2
    ring
  rw [Finset.prod_mul_distrib, hw, mul_comm]

private lemma sector_probability {lam : ℝ} (h0 : 0 < lam) {n : ℕ}
    (i : Fin (n+1)) (t : ℝ) (a : Fin n → ℝ) :
    iidExp lam (n+1) (strictSector i ∩ race ⁻¹' (Ioi t ×ˢ univ.pi (fun j => Ioi (a j)))) =
      ENNReal.ofReal ((n+1 : ℝ)⁻¹) * (expMeasure (lam * (n+1))).prod (iidExp lam n)
        (Ioi t ×ˢ univ.pi (fun j => Ioi (a j))) := by
  let := isProbabilityMeasure_expMeasure h0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have he : MeasurePreserving e (iidExp lam (n+1)) ((expMeasure lam).prod (iidExp lam n)) :=
    measurePreserving_piFinSuccAbove (fun _ => expMeasure lam) i
  let A : Set (ℝ × (Fin n → ℝ)) :=
    {z | t < z.1 ∧ ∀ j : Fin n, z.1 + max 0 (a j) < z.2 j}
  have hA : MeasurableSet A := by
    have h : A = {z | t < z.1} ∩ ⋂ j : Fin n, {z | z.1 + max 0 (a j) < z.2 j} := by
      ext z
      simp [A]
    rw [h]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (MeasurableSet.iInter fun j => measurableSet_lt
        (measurable_fst.fun_add measurable_const) ((measurable_pi_apply j).comp measurable_snd))
  have hs : strictSector i ∩ race ⁻¹' (Ioi t ×ˢ univ.pi (fun j => Ioi (a j))) =
      e ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨hx, hR⟩
      change race x ∈ Ioi t ×ˢ univ.pi (fun j => Ioi (a j)) at hR
      rw [race, winner_eq_of_strict x i hx] at hR
      refine ⟨hR.1, fun j => ?_⟩
      have h := hR.2 j (mem_univ j)
      change a j < x (i.succAbove j) - x i at h
      change x i + max 0 (a j) < x (i.succAbove j)
      rw [add_max]
      exact max_lt (by simpa using hx j) (by linarith)
    · intro hx
      change t < x i ∧ ∀ j, x i + max 0 (a j) < x (i.succAbove j) at hx
      have hi : x ∈ strictSector i := fun j =>
        (le_add_of_nonneg_right (le_max_left 0 (a j))).trans_lt (hx.2 j)
      refine ⟨hi, ?_⟩
      change race x ∈ Ioi t ×ˢ univ.pi (fun j => Ioi (a j))
      rw [race, winner_eq_of_strict x i hi]
      refine ⟨hx.1, fun j _ => ?_⟩
      change a j < x (i.succAbove j) - x i
      linarith [(le_max_right 0 (a j)), hx.2 j]
  rw [hs, ← Measure.map_apply e.measurable hA, he.map_eq, Measure.prod_apply hA]
  have hsec (x : ℝ) : Prod.mk x ⁻¹' A =
      if t < x then univ.pi (fun j => Ioi (x + max 0 (a j))) else ∅ := by
    by_cases hx : t < x <;> ext y <;> simp [A, hx]
  simp_rw [hsec, apply_ite, measure_empty, iidExp, Measure.pi_pi]
  change (∫⁻ x, (Ioi t).indicator
    (fun x => ∏ j, expMeasure lam (Ioi (x + max 0 (a j)))) x ∂expMeasure lam) = _
  rw [lintegral_indicator measurableSet_Ioi]
  have hcongr :
      ∫⁻ x in Ioi t, (∏ j, expMeasure lam (Ioi (x + max 0 (a j)))) ∂expMeasure lam =
        ∫⁻ x in Ioi t, (∏ j, expMeasure lam (Ioi (a j))) * raceWeight lam n x ∂expMeasure lam := by
    apply lintegral_congr_ae
    filter_upwards [(exp_ae_nonneg h0).filter_mono (ae_restrict_le (s := Ioi t))]
      with x hx using product_tails h0 n hx a
  rw [hcongr, lintegral_const_mul _ (measurable_raceWeight _ _),
    ← withDensity_apply _ measurableSet_Ioi, tilted_exp lam h0 n,
    Measure.smul_apply, Measure.prod_prod, Measure.pi_pi, smul_eq_mul]
  ac_rfl

private lemma sector_union_probability {lam : ℝ} (h0 : 0 < lam) (n : ℕ)
    (t : ℝ) (a : Fin n → ℝ) :
    iidExp lam (n+1) (⋃ i : Fin (n+1),
        strictSector i ∩ race ⁻¹' (Ioi t ×ˢ univ.pi (fun j => Ioi (a j)))) =
      (expMeasure (lam * (n+1))).prod (iidExp lam n)
        (Ioi t ×ˢ univ.pi (fun j => Ioi (a j))) := by
  let R := Ioi t ×ˢ univ.pi (fun j => Ioi (a j))
  have hR : MeasurableSet R := measurableSet_Ioi.prod (.univ_pi fun _ => measurableSet_Ioi)
  have hd : Pairwise (fun i j : Fin (n+1) =>
      Disjoint (strictSector i ∩ race ⁻¹' R) (strictSector j ∩ race ⁻¹' R)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij ((winner_eq_of_strict x i hx.1).symm.trans (winner_eq_of_strict x j hy.1))
  rw [measure_iUnion hd (fun i => (measurable_strictSector i).inter (measurable_race n hR))]
  simp only [R, sector_probability h0]
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have hn : ((↑(n+1 : ℕ)) : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 := by
    rw [Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity)]
  rw [hn, ENNReal.ofReal_one, one_mul]

private noncomputable def raySpanning (μ : Measure ℝ) [IsFiniteMeasure μ] :
    μ.FiniteSpanningSetsIn (range (Ioi : ℝ → Set ℝ)) where
  set k := Ioi (-(k : ℝ))
  set_mem k := ⟨_, rfl⟩
  finite k := measure_lt_top _ _
  spanning := by
    ext x
    simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    exact ⟨k, by linarith⟩

private lemma race_law {lam : ℝ} (h0 : 0 < lam) (n : ℕ) :
    HasLaw (@race n) ((expMeasure (lam * (n+1))).prod (iidExp lam n)) (iidExp lam (n+1)) := by
  let := isProbabilityMeasure_expMeasure h0
  let := isProbabilityMeasure_expMeasure (r := lam * (n+1)) (by positivity)
  have hcover : ∀ᵐ x ∂iidExp lam (n+1), x ∈ ⋃ i : Fin (n+1), strictSector i := by
    apply (mem_ae_iff_prob_eq_one (.iUnion measurable_strictSector)).mpr
    apply le_antisymm prob_le_one
    have hm := sector_union_probability h0 n 0 (fun _ => 0)
    rw [Measure.prod_prod, Measure.pi_pi, expTail (by positivity : 0 < lam * (n+1))] at hm
    simp only [expTail h0, max_self, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      Finset.prod_const_one, mul_one] at hm
    rw [← hm]
    exact measure_mono (iUnion_mono fun _ => inter_subset_left)
  refine ⟨(measurable_race n).aemeasurable, Eq.symm ?_⟩
  let C := range (Ioi : ℝ → Set ℝ)
  let D := univ.pi '' (univ.pi fun _ : Fin n => C)
  have hC : generateFrom C = borel ℝ := (borel_eq_generateFrom_Ioi ℝ).symm
  have hD : generateFrom D = (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
    generateFrom_eq_pi (fun _ => hC) (fun _ =>
      (raySpanning (expMeasure lam)).isCountablySpanning)
  refine Measure.prod_eq_generateFrom hC hD isPiSystem_Ioi (IsPiSystem.pi fun _ => isPiSystem_Ioi)
    (raySpanning _) (Measure.FiniteSpanningSetsIn.pi fun _ => raySpanning _) ?_
  rintro _ ⟨t, rfl⟩ _ ⟨s, hs, rfl⟩
  have h (j : Fin n) : ∃ a : ℝ, Ioi a = s j := hs j (mem_univ j)
  choose a ha using h
  have he : s = fun j => Ioi (a j) := by funext j; exact (ha j).symm
  subst s
  rw [Measure.map_apply (measurable_race n) (measurableSet_Ioi.prod
    (.univ_pi fun _ => measurableSet_Ioi))]
  have hE : (race ⁻¹' (Ioi t ×ˢ univ.pi fun j => Ioi (a j))) =ᵐ[iidExp lam (n+1)]
      (⋃ i : Fin (n+1), strictSector i ∩ race ⁻¹' (Ioi t ×ˢ univ.pi fun j => Ioi (a j))) := by
    filter_upwards [hcover] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact propext ⟨fun h => mem_iUnion.mpr ⟨i, hi, h⟩,
      fun h => (mem_iUnion.mp h).choose_spec.2⟩
  rw [measure_congr hE, sector_union_probability h0, Measure.prod_prod]

private noncomputable def gap (i : ℕ) (ω : ℕ → ℝ) : ℝ :=
  yuleJump ω (i+1) - yuleJump ω i

private lemma measurable_gap (i : ℕ) : Measurable (gap i) :=
  (measurable_yuleJump _).fun_sub (measurable_yuleJump _)

private noncomputable def gapProduct (lam : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => expMeasure (lam * ((i.val : ℝ)+1))

private lemma gapProduct_probability {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    IsProbabilityMeasure (gapProduct lam k) := by
  let : ∀ i : Fin k, IsProbabilityMeasure (expMeasure (lam * ((i.val : ℝ)+1))) :=
    fun i => isProbabilityMeasure_expMeasure (by positivity)
  unfold gapProduct
  infer_instance

private noncomputable def aliveVec (k : ℕ) (ω : ℕ → ℝ) (i : Fin (k+1)) : ℝ :=
  (yuleAlive ω k)[i.val]?.getD 0

private lemma ofFn_aliveVec (k : ℕ) (ω : ℕ → ℝ) :
    List.ofFn (aliveVec k ω) = yuleAlive ω k := by
  apply List.ext_getElem
  · simp [yuleAlive_length]
  · intro j hj hj'
    rw [List.getElem_ofFn]
    simp only [aliveVec, List.getElem?_eq_getElem hj', Option.getD_some]

private noncomputable def residual (k : ℕ) (ω : ℕ → ℝ) (i : Fin (k+1)) : ℝ :=
  aliveVec k ω i - yuleJump ω k

private noncomputable def state (k : ℕ) (ω : ℕ → ℝ) :
    (Fin k → ℝ) × (Fin (k+1) → ℝ) :=
  (fun i => gap i.val ω, residual k ω)

private lemma measurable_state (k : ℕ) : Measurable (state k) :=
  (measurable_pi_iff.mpr fun i : Fin k => measurable_gap i.val).prodMk
    (measurable_pi_iff.mpr fun i : Fin (k+1) => (measurable_yuleAlive_coord k i.val).fun_sub
      (measurable_yuleJump k))

private lemma state_congr (k : ℕ) (ω ω' : ℕ → ℝ)
    (h : ∀ i < 2*k+1, ω i = ω' i) : state k ω = state k ω' := by
  have hj (i : ℕ) (hi : i ≤ k+1) : yuleJump ω i = yuleJump ω' i := by
    cases i with
    | zero => rfl
    | succ i => exact yuleJump_congr i fun j hj => h j (by omega)
  apply Prod.ext
  · funext i
    exact congrArg₂ (· - ·) (hj (i.val+1) (by omega)) (hj i.val (by omega))
  · funext i
    unfold state residual aliveVec
    rw [yuleAlive_congr k h, hj k (by omega)]

private noncomputable def fresh (k : ℕ) (ω : ℕ → ℝ) (i : Fin 2) : ℝ :=
  ω (2*k+1+i.val)

private lemma coord_law {lam : ℝ} (h0 : 0 < lam) {n : ℕ} (f : Fin n → ℕ)
    (hf : Function.Injective f) :
    HasLaw (fun ω i => ω (f i)) (iidExp lam n) (yuleMeasure lam) := by
  let := isProbabilityMeasure_expMeasure h0
  refine ⟨(measurable_pi_iff.mpr fun i => measurable_pi_apply (f i)).aemeasurable, ?_⟩
  rw [yuleMeasure, Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi]

private lemma fresh_law {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    HasLaw (fresh k) (iidExp lam 2) (yuleMeasure lam) :=
  coord_law h0 _ fun i j h => Fin.ext (by omega)

private lemma indep_fresh {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    IndepFun (state k) (fresh k) (yuleMeasure lam) := by
  apply indepFun_fresh h0 (measurable_state k) (state_congr k)
    {2*k+1, 2*k+2} (fun i : Fin 2 => 2*k+1+i.val)
  · intro i
    fin_cases i <;> simp
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    omega

private lemma erase_ofFn {n : ℕ} (f : Fin (n+1) → ℝ) (i : Fin (n+1))
    (hf : Function.Injective f) :
    (List.ofFn f).erase (f i) = List.ofFn (fun j => f (i.succAbove j)) := by
  have hi : i.val < (List.ofFn f).length := List.length_ofFn.symm ▸ i.isLt
  have hidx : (List.ofFn f).idxOf? (f i) = some i.val := by
    refine List.idxOf?_eq_some_iff.mpr ⟨hi, by rw [List.getElem_ofFn], ?_⟩
    intro j hj he
    rw [List.getElem_ofFn] at he
    have := congrArg Fin.val (hf he)
    exact (Nat.ne_of_lt hj) this
  rw [List.erase_eq_eraseIdx, hidx]
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt hi]
    simp
  · intro j hj hj'
    rw [List.getElem_eraseIdx, List.getElem_ofFn (f := fun j => f (i.succAbove j))]
    have hjn : j < n := by rwa [List.length_ofFn] at hj'
    let j' : Fin n := ⟨j, hjn⟩
    change _ = f (i.succAbove j')
    split_ifs with hjlt
    · rw [Fin.succAbove_of_castSucc_lt i j' hjlt, List.getElem_ofFn]
      exact congrArg f (Fin.ext rfl)
    · rw [Fin.succAbove_of_le_castSucc i j' (Nat.le_of_not_gt hjlt), List.getElem_ofFn]
      exact congrArg f (Fin.ext rfl)

private noncomputable def advance {k : ℕ}
    (p : ((Fin k → ℝ) × (Fin (k+1) → ℝ)) × (Fin 2 → ℝ)) :
    (Fin (k+1) → ℝ) × (Fin (k+2) → ℝ) :=
  (Fin.snoc p.1.1 (race p.1.2).1, Fin.append (race p.1.2).2 p.2)

private lemma advance_eq (k : ℕ) (ω : ℕ → ℝ) (hn : (yuleAlive ω k).Nodup) :
    advance (state k ω, fresh k ω) = state (k+1) ω := by
  let i := winner (residual k ω)
  have he : aliveVec k ω i = yuleJump ω (k+1) := by
    have hm := yuleJump_min_spec ω k
    rw [← ofFn_aliveVec] at hm
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm.1
    have hl := winner_le (residual k ω) j
    change aliveVec k ω i - yuleJump ω k ≤ aliveVec k ω j - yuleJump ω k at hl
    have hi := hm.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    linarith
  have hi : Function.Injective (aliveVec k ω) :=
    List.nodup_ofFn.mp ((ofFn_aliveVec k ω).symm ▸ hn)
  apply Prod.ext
  · change Fin.snoc (fun j : Fin k => gap j.val ω) (residual k ω i) =
      fun j : Fin (k+1) => gap j.val ω
    have hd : residual k ω i = gap k ω := by rw [residual, he, gap]
    rw [hd]
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp
  · change Fin.append (fun j => residual k ω (i.succAbove j) - residual k ω i) (fresh k ω) =
      residual (k+1) ω
    apply List.ofFn_injective
    rw [List.ofFn_fin_append]
    have hleft : List.ofFn (fun j => residual k ω (i.succAbove j) - residual k ω i) =
        ((yuleAlive ω k).erase (yuleJump ω (k+1))).map (· - yuleJump ω (k+1)) := by
      rw [← he, ← ofFn_aliveVec k ω, erase_ofFn _ i hi, ← List.ofFn_comp']
      congr 1
      funext j
      unfold residual
      ring
    rw [hleft]
    have hright : List.ofFn (fresh k ω) = [ω (2*k+1), ω (2*k+2)] := by
      simp [List.ofFn_succ, fresh, Fin.val_succ, Nat.add_assoc]
    rw [hright]
    change _ = List.ofFn (fun j => aliveVec (k+1) ω j - yuleJump ω (k+1))
    rw [List.ofFn_comp' (aliveVec (k+1) ω) (· - yuleJump ω (k+1)), ofFn_aliveVec]
    simp only [yuleAlive, List.map_append, List.map_cons, List.map_nil]
    change _ = _ ++
      [yuleJump ω (k+1) + ω (2*k+1) - yuleJump ω (k+1),
        yuleJump ω (k+1) + ω (2*k+2) - yuleJump ω (k+1)]
    simp [yuleJump]

private lemma preserving_snoc {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    MeasurePreserving (fun p : (Fin k → ℝ) × ℝ => Fin.snoc p.1 p.2)
      ((gapProduct lam k).prod (expMeasure (lam * (k+1)))) (gapProduct lam (k+1)) := by
  let := gapProduct_probability h0 k
  let μ (i : Fin (k+1)) := expMeasure (lam * ((i.val : ℝ)+1))
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    isProbabilityMeasure_expMeasure (by positivity)
  let : IsProbabilityMeasure (expMeasure (lam * (k+1))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have h : MeasurePreserving (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k+1) => ℝ) (Fin.last k)) (gapProduct lam (k+1))
      ((expMeasure (lam * (k+1))).prod (gapProduct lam k)) := by
    simpa [μ, gapProduct] using measurePreserving_piFinSuccAbove μ (Fin.last k)
  have h' := (MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k+1) => ℝ) (Fin.last k)) h).comp
      (Measure.measurePreserving_swap (μ := gapProduct lam k) (ν := expMeasure (lam * (k+1))))
  -- The inverse inserts the new time after all the earlier ones.
  convert h' using 1
  funext p j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

private lemma preserving_append {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    MeasurePreserving (fun p : (Fin k → ℝ) × (Fin 2 → ℝ) => Fin.append p.1 p.2)
      ((iidExp lam k).prod (iidExp lam 2)) (iidExp lam (k+2)) := by
  let := isProbabilityMeasure_expMeasure h0
  have hm : Measurable (fun p : (Fin k → ℝ) × (Fin 2 → ℝ) => Fin.append p.1 p.2) := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_fst : Measurable (Prod.fst : (Fin k → ℝ) × (Fin 2 → ℝ) → _))
    · simpa only [Fin.append_right, Function.comp_def] using (measurable_pi_apply j).comp
        (measurable_snd : Measurable (Prod.snd : (Fin k → ℝ) × (Fin 2 → ℝ) → _))
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have he : (fun p : (Fin k → ℝ) × (Fin 2 → ℝ) => Fin.append p.1 p.2) ⁻¹' univ.pi s =
      (univ.pi fun j => s (Fin.castAdd 2 j)) ×ˢ (univ.pi fun j => s (Fin.natAdd k j)) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    exact ⟨fun h => ⟨fun j => by simpa only [Fin.append_left] using h (Fin.castAdd 2 j),
      fun j => by simpa only [Fin.append_right] using h (Fin.natAdd k j)⟩,
      fun ⟨h₁, h₂⟩ i => Fin.addCases (fun j => by simpa only [Fin.append_left] using h₁ j)
        (fun j => by simpa only [Fin.append_right] using h₂ j) i⟩
  rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma state_law {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    HasLaw (state k) ((gapProduct lam k).prod (iidExp lam (k+1))) (yuleMeasure lam) := by
  let := isProbabilityMeasure_expMeasure h0
  let : IsProbabilityMeasure (yuleMeasure lam) := by unfold yuleMeasure; infer_instance
  induction k with
  | zero =>
    have h₀ : HasLaw (fun _ : ℕ → ℝ => (Fin.elim0 : Fin 0 → ℝ)) (gapProduct lam 0)
        (yuleMeasure lam) := by
      simpa only [show (fun (ω : ℕ → ℝ) (i : Fin 0) => ω i.val) =
        (fun _ => (Fin.elim0 : Fin 0 → ℝ)) by funext ω i; exact Fin.elim0 i,
        show iidExp lam 0 = gapProduct lam 0 from congrArg Measure.pi
          (funext fun i => Fin.elim0 i)] using coord_law h0 (fun i : Fin 0 => i.val) Fin.val_injective
    have h₁ := coord_law h0 (fun i : Fin 1 => i.val) Fin.val_injective
    have hp := (indepFun_const_left (μ := yuleMeasure lam) (Fin.elim0 : Fin 0 → ℝ)
      (fun (ω : ℕ → ℝ) (i : Fin 1) => ω i.val)).hasLaw_prod h₀ h₁
    apply hp.congr
    refine Filter.Eventually.of_forall fun ω => Prod.ext (Subsingleton.elim _ _) ?_
    funext i
    fin_cases i
    simp [state, residual, aliveVec, yuleAlive, yuleJump]
  | succ k ih =>
    let μ := gapProduct lam k
    let ν := expMeasure (lam * (k+1))
    let σ := iidExp lam k
    let τ := iidExp lam 2
    let : IsProbabilityMeasure μ := gapProduct_probability h0 k
    let : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure (by positivity)
    have hinput := (indep_fresh h0 k).hasLaw_prod ih (fresh_law h0 k)
    have hr := race_law h0 k
    have hsplit := ((MeasurePreserving.id μ).prod
      (show MeasurePreserving (@race k) (iidExp lam (k+1)) (ν.prod σ) from
        ⟨measurable_race k, hr.map_eq⟩)).prod (MeasurePreserving.id τ)
    have hregroup := (measurePreserving_prodAssoc (μ.prod ν) σ τ).comp
      ((MeasurePreserving.symm MeasurableEquiv.prodAssoc
        (measurePreserving_prodAssoc μ ν σ)).prod (MeasurePreserving.id τ))
    have hcombine := (preserving_snoc h0 k).prod (preserving_append h0 k)
    have hstep : HasLaw (@advance k) ((gapProduct lam (k+1)).prod (iidExp lam (k+2)))
        (((gapProduct lam k).prod (iidExp lam (k+1))).prod (iidExp lam 2)) :=
      ⟨(hcombine.comp (hregroup.comp hsplit)).measurable.aemeasurable,
        (hcombine.comp (hregroup.comp hsplit)).map_eq⟩
    apply (hstep.comp hinput).congr
    filter_upwards [ae_yuleAlive_nodup h0] with ω hn using (advance_eq k ω (hn k)).symm

private lemma prefix_law {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    HasLaw (fun ω (i : Fin k) => gap i.val ω) (gapProduct lam k) (yuleMeasure lam) := by
  let := isProbabilityMeasure_expMeasure h0
  exact (show HasLaw Prod.fst (gapProduct lam k)
    ((gapProduct lam k).prod (iidExp lam (k+1))) from
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩).comp
      (state_law h0 k)

private lemma gap_law {lam : ℝ} (h0 : 0 < lam) (i : ℕ) :
    HasLaw (gap i) (expMeasure (lam * (i+1))) (yuleMeasure lam) := by
  let : ∀ j : Fin (i+1), IsProbabilityMeasure (expMeasure (lam * ((j.val : ℝ)+1))) :=
    fun j => isProbabilityMeasure_expMeasure (by positivity)
  exact (show HasLaw (fun a : Fin (i+1) → ℝ => a (Fin.last i))
    (expMeasure (lam * (i+1))) (gapProduct lam (i+1)) from
    ⟨(measurable_pi_apply _).aemeasurable, by
      simpa only [gapProduct, Function.eval, measure_univ, Finset.prod_const_one, one_smul,
        Fin.val_last] using
        (Measure.pi_map_eval (fun j : Fin (i+1) => expMeasure (lam * ((j.val : ℝ)+1)))
          (Fin.last i))⟩).comp
      (prefix_law h0 (i+1))

/-- The gaps between consecutive splits are independent exponentials with the total live rate. -/
public theorem proposition1_3_i_proof (lam : ℝ) (h0 : 0 < lam) :
    iIndepFun (fun i ω => yuleJump ω (i + 1) - yuleJump ω i) (yuleMeasure lam) ∧
      ∀ i : ℕ, HasLaw (fun ω => yuleJump ω (i + 1) - yuleJump ω i)
        (expMeasure (lam * (i + 1))) (yuleMeasure lam) := by
  change iIndepFun gap (yuleMeasure lam) ∧ _
  refine ⟨?_, gap_law h0⟩
  let := isProbabilityMeasure_expMeasure h0
  let : IsProbabilityMeasure (yuleMeasure lam) := by unfold yuleMeasure; infer_instance
  apply iIndepFun_iff_finset.mpr
  intro S
  let k := S.sup id + 1
  let e (i : S) : Fin k := ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have hp := (iIndepFun_iff_hasLaw_pi_pi fun i : Fin k => gap_law h0 i.val).mpr (prefix_law h0 k)
  exact hp.precomp (g := e) he

private lemma gap_laplace {lam : ℝ} (h0 : 0 < lam) (i : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * gap i ω))) ∂yuleMeasure lam) =
      ENNReal.ofReal (((i : ℝ)+1) / ((i : ℝ)+2)) := by
  let r := lam * ((i : ℝ)+1)
  have hr : 0 < r := by dsimp [r]; positivity
  let := isProbabilityMeasure_expMeasure (r := r + lam) (by positivity)
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(lam * x))) := by fun_prop
  have hm' := lintegral_map hm (measurable_gap i)
    (μ := yuleMeasure lam)
  rw [(gap_law h0 i).map_eq] at hm'
  rw [← hm']
  change (∫⁻ x, ENNReal.ofReal (Real.exp (-(lam * x))) ∂expMeasure r) = _
  rw [← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, tilted_exp_rates hr h0.le,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hsum : r + lam = lam * ((i : ℝ)+2) := by dsimp [r]; ring
  rw [hsum]
  congr 1
  dsimp [r]
  field_simp

private lemma sum_gaps (ω : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, gap i ω) = yuleJump ω k := by
  induction k with
  | zero => simp [yuleJump]
  | succ k ih => rw [Finset.sum_range_succ, ih, gap]; ring

private lemma laplace_yuleJump {lam : ℝ} (h0 : 0 < lam) (k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-(lam * yuleJump ω k))) ∂yuleMeasure lam) =
      ENNReal.ofReal (((k : ℝ)+1)⁻¹) := by
  let X i (ω : ℕ → ℝ) := ENNReal.ofReal (Real.exp (-(lam * gap i ω)))
  have hm (i : ℕ) : Measurable (X i) :=
    (show Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(lam * x))) by fun_prop).comp
      (measurable_gap i)
  have hind : iIndepFun X (yuleMeasure lam) :=
    (proposition1_3_i_proof lam h0).1.comp (fun _ x => ENNReal.ofReal (Real.exp (-(lam * x))))
      (fun _ => by fun_prop)
  have hpoint (ω : ℕ → ℝ) :
      ENNReal.ofReal (Real.exp (-(lam * yuleJump ω k))) = ∏ i ∈ Finset.range k, X i ω := by
    simp only [X, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← Real.exp_sum]
    simp_rw [← neg_mul, ← Finset.mul_sum, sum_gaps]
  simp_rw [hpoint]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind hm]
  simp_rw [show ∀ i, (∫⁻ ω, X i ω ∂yuleMeasure lam) =
    ENNReal.ofReal (((i : ℝ)+1) / ((i : ℝ)+2)) from gap_laplace h0]
  clear hpoint
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

/-- Almost surely the Yule jump times diverge, so a bounded interval contains finitely many splits. -/
public theorem ae_yuleJump_tendsto_atTop {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam, Tendsto (yuleJump ω) atTop atTop := by
  have hunbounded (t : ℕ) : ∀ᵐ ω ∂yuleMeasure lam, ∃ k, (t : ℝ) < yuleJump ω k := by
    rw [ae_iff]
    push Not
    let B : Set (ℕ → ℝ) := {ω | ∀ k, yuleJump ω k ≤ (t : ℝ)}
    change yuleMeasure lam B = 0
    let c := ENNReal.ofReal (Real.exp (-(lam * (t : ℝ))))
    have hc : c ≠ 0 := by simp [c, Real.exp_pos]
    have hbound (k : ℕ) : c * yuleMeasure lam B ≤ ENNReal.ofReal (((k : ℝ)+1)⁻¹) := by
      let F (ω : ℕ → ℝ) := ENNReal.ofReal (Real.exp (-(lam * yuleJump ω k)))
      have hm : Measurable F :=
        (show Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(lam * x))) by fun_prop).comp
          (measurable_yuleJump k)
      have hB : B ⊆ {ω | c ≤ F ω} := fun ω hω =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_left (hω k) h0.le)))
      calc
        _ ≤ c * yuleMeasure lam {ω | c ≤ F ω} :=
          by gcongr
        _ ≤ ∫⁻ ω, F ω ∂yuleMeasure lam := mul_meas_ge_le_lintegral hm c
        _ = _ := laplace_yuleJump h0 k
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ)+1)⁻¹)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hcast)
    have hz : c * yuleMeasure lam B = 0 :=
      le_antisymm (ge_of_tendsto' ht hbound) bot_le
    exact (mul_eq_zero.mp hz).resolve_left hc
  have hu : ∀ᵐ ω ∂yuleMeasure lam, ∀ t : ℕ, ∃ k, (t : ℝ) < yuleJump ω k :=
    ae_all_iff.mpr hunbounded
  filter_upwards [ae_strictMono_yuleJump h0, hu] with ω hm hu
  refine tendsto_atTop.mpr fun t => ?_
  obtain ⟨m, hm'⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := hu m
  exact eventually_atTop.mpr ⟨k, fun j hj => (hm'.trans hk).le.trans (hm.monotone hj)⟩

end ChaseEscape.Yule
