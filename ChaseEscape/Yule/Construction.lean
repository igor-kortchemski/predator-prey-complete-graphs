module

public import ChaseEscape.Clocks
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Independence.InfinitePi

/-! # The finite individual-clock construction of a Yule process -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ChaseEscape.Yule

private lemma min_spec (l : List ℝ) (hl : l ≠ []) :
    l.min?.getD 0 ∈ l ∧ ∀ x ∈ l, l.min?.getD 0 ≤ x := by
  cases h : l.min? with
  | none => exact (hl (List.min?_eq_none_iff.mp h)).elim
  | some a => simpa [h] using List.min?_eq_some_iff.mp h

/-- After the (k)-th split there are (k+1) live individuals. -/
theorem yuleAlive_length (ω : ℕ → ℝ) (k : ℕ) : (yuleAlive ω k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : yuleAlive ω k ≠ [] := by intro h; simp [h] at ih
    have he := List.length_erase_add_one (min_spec _ hn).1
    simp only [yuleAlive, List.length_append, List.length_cons, List.length_nil]
    omega

/-- The next jump is the least death time in the live population. -/
theorem yuleJump_min_spec (ω : ℕ → ℝ) (k : ℕ) :
    yuleJump ω (k + 1) ∈ yuleAlive ω k ∧
      ∀ x ∈ yuleAlive ω k, yuleJump ω (k + 1) ≤ x :=
  min_spec _ (by have := yuleAlive_length ω k; intro h; simp [h] at this)

private lemma exists_first {l : List ℝ} {a : ℝ} (ha : a ∈ l) :
    ∃ i : ℕ, ∃ hi : i < l.length, l[i] = a := by
  exact ⟨List.idxOf a l, List.idxOf_lt_length_iff.mpr ha, List.getElem_idxOf _⟩

private lemma erase_first {l : List ℝ} {a : ℝ} (ha : a ∈ l) :
    l.erase a = l.eraseIdx (Nat.find (exists_first ha)) := by
  have hidx : l.idxOf? a = some (Nat.find (exists_first ha)) := by
    obtain ⟨hi, he⟩ := Nat.find_spec (exists_first ha)
    refine List.idxOf?_eq_some_iff.mpr ⟨hi, he, ?_⟩
    intro j hj
    exact fun h => Nat.find_min (exists_first ha) hj ⟨by omega, h⟩
  rw [List.erase_eq_eraseIdx, hidx]

private lemma measurable_min {Ω : Type*} [MeasurableSpace Ω] {l : Ω → List ℝ} {n : ℕ}
    (hlen : ∀ ω, (l ω).length = n + 1)
    (hm : ∀ j : ℕ, Measurable fun ω => (l ω)[j]?.getD 0) :
    Measurable fun ω => (l ω).min?.getD 0 := by
  apply measurable_of_Iic
  intro a
  have he : (fun ω => (l ω).min?.getD 0) ⁻¹' Iic a =
      ⋃ i : Fin (n + 1), {ω | (l ω)[i.val]?.getD 0 ≤ a} := by
    ext ω
    have hne : l ω ≠ [] := by intro hh; simpa [hh] using hlen ω
    obtain ⟨hmem, hle⟩ := min_spec (l ω) hne
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := exists_first hmem
      refine ⟨⟨j, by simpa [hlen] using hj⟩, ?_⟩
      simpa [List.getElem?_eq_getElem hj, he] using h
    · rintro ⟨i, hi⟩
      have hj : i.val < (l ω).length := by simpa [hlen] using i.isLt
      rw [List.getElem?_eq_getElem hj, Option.getD_some] at hi
      exact (hle _ (List.getElem_mem hj)).trans hi
  rw [he]
  exact MeasurableSet.iUnion fun i => measurableSet_le (hm i.val) measurable_const

private lemma measurable_erase {Ω : Type*} [MeasurableSpace Ω] {l : Ω → List ℝ} {a : Ω → ℝ}
    {n : ℕ} (hlen : ∀ ω, (l ω).length = n + 1) (ha : ∀ ω, a ω ∈ l ω)
    (hm : ∀ j : ℕ, Measurable fun ω => (l ω)[j]?.getD 0) (hma : Measurable a) (j : ℕ) :
    Measurable fun ω => ((l ω).erase (a ω))[j]?.getD 0 := by
  classical
  let p (ω : Ω) (i : ℕ) := ∃ hi : i < (l ω).length, (l ω)[i] = a ω
  let idx (ω : Ω) := Nat.find (show ∃ i, p ω i from exists_first (ha ω))
  have hi : Measurable idx := by
    apply measurable_find
    intro i
    by_cases h : i < n + 1
    · convert measurableSet_eq_fun (hm i) hma using 1
      ext ω
      have h' : i < (l ω).length := by simpa [hlen] using h
      simp [p, h']
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set Ω)) using 1
      ext ω
      change (∃ hi : i < (l ω).length, (l ω)[i] = a ω) ↔ False
      exact ⟨fun ⟨hi, _⟩ => h (hlen ω ▸ hi), False.elim⟩
  have hlen' (ω : Ω) : ((l ω).erase (a ω)).length = n := by
    have := List.length_erase_add_one (ha ω)
    rw [hlen] at this
    omega
  by_cases hj : j < n
  · have he (ω : Ω) :
        ((l ω).erase (a ω))[j]?.getD 0 =
          if j < idx ω then (l ω)[j]?.getD 0 else (l ω)[j+1]?.getD 0 := by
      have hErase := erase_first (ha ω)
      have h : j < ((l ω).eraseIdx (idx ω)).length := by
        change j < ((l ω).eraseIdx (Nat.find (exists_first (ha ω)))).length
        rw [← hErase, hlen']
        exact hj
      rw [hErase, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_eraseIdx]
      have h₀ : j < (l ω).length := by rw [hlen]; omega
      have h₁ : j + 1 < (l ω).length := by rw [hlen]; omega
      simp only [List.getElem?_eq_getElem h₀, List.getElem?_eq_getElem h₁, Option.getD_some]
      rfl
    simp only [he]
    exact Measurable.ite (measurableSet_lt measurable_const hi) (hm j) (hm (j+1))
  · have he (ω : Ω) : ((l ω).erase (a ω))[j]?.getD 0 = 0 := by
      have h : ((l ω).erase (a ω)).length ≤ j := by rw [hlen']; exact Nat.le_of_not_gt hj
      rw [List.getElem?_eq_none h, Option.getD_none]
    simp only [he]
    exact measurable_const

/-- Each coordinate of the live list, padded by zeros, is measurable. -/
theorem measurable_yuleAlive_coord (k j : ℕ) :
    Measurable fun ω : ℕ → ℝ => (yuleAlive ω k)[j]?.getD 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simpa [yuleAlive] using (measurable_pi_apply 0 : Measurable fun ω : ℕ → ℝ => ω 0)
    | succ j => simp [yuleAlive]
  | succ k ih =>
    let J (ω : ℕ → ℝ) := yuleJump ω (k + 1)
    have hJ : Measurable J := measurable_min (fun ω => yuleAlive_length ω k) ih
    let l (ω : ℕ → ℝ) := (yuleAlive ω k).erase (J ω)
    have hlen (ω : ℕ → ℝ) : (l ω).length = k := by
      have h := List.length_erase_add_one (yuleJump_min_spec ω k).1
      rw [yuleAlive_length] at h
      exact Nat.add_right_cancel h
    have hl := measurable_erase (fun ω => yuleAlive_length ω k)
      (fun ω => (yuleJump_min_spec ω k).1) ih hJ j
    change Measurable fun ω =>
      ((l ω) ++ [J ω + ω (2*k+1), J ω + ω (2*k+2)])[j]?.getD 0
    simp only [List.getElem?_append, hlen]
    split_ifs with hj
    · exact hl
    · cases h : j - k with
      | zero => simpa [h] using hJ.fun_add (measurable_pi_apply (2*k+1))
      | succ m =>
        cases m with
        | zero => simpa [h] using hJ.fun_add (measurable_pi_apply (2*k+2))
        | succ m => simp

/-- The measurable structure on real lists given by length and padded coordinates. -/
@[instance_reducible] def aliveMeasurableSpace : MeasurableSpace (List ℝ) :=
  MeasurableSpace.comap (fun l : List ℝ => (l.length, fun j : ℕ => l[j]?.getD 0)) inferInstance

/-- The live list is measurable for the length and coordinate measurable structure. -/
theorem measurable_yuleAlive (k : ℕ) :
    @Measurable (ℕ → ℝ) (List ℝ) inferInstance aliveMeasurableSpace (fun ω => yuleAlive ω k) := by
  apply measurable_comap_iff.mpr
  exact (show Measurable (fun ω : ℕ → ℝ => (yuleAlive ω k).length) by
    simpa only [yuleAlive_length] using measurable_const).prodMk
      (measurable_pi_iff.mpr (measurable_yuleAlive_coord k))

/-- Each jump time of the individual-clock process is measurable. -/
theorem measurable_yuleJump (k : ℕ) : Measurable fun ω : ℕ → ℝ => yuleJump ω k := by
  cases k with
  | zero => exact measurable_const
  | succ k => exact measurable_min (fun ω => yuleAlive_length ω k) (measurable_yuleAlive_coord k)

/-- The Yule process is jointly measurable in the sample and time. -/
theorem measurable_yuleProc : Measurable fun z : (ℕ → ℝ) × ℝ => yuleProc z.1 z.2 := by
  have hm : Measurable fun z : (ℕ → ℝ) × ℝ => {k : ℕ | 1 ≤ k ∧ yuleJump z.1 k ≤ z.2} := by
    apply Measurable.of_mem
    intro k
    apply measurable_to_prop
    by_cases hk : 1 ≤ k
    · simpa [hk] using
        measurableSet_le ((measurable_yuleJump k).comp measurable_fst) measurable_snd
    · simp [hk]
  exact (measurable_const (a := 1)).add (measurable_ncard.comp hm)

/-- The state after split `k` uses only the first `2*k+1` lifetimes. -/
theorem yuleAlive_congr {ω ω' : ℕ → ℝ} (k : ℕ)
    (h : ∀ i < 2*k+1, ω i = ω' i) : yuleAlive ω k = yuleAlive ω' k := by
  induction k with
  | zero => simp [yuleAlive, h 0 (by omega)]
  | succ k ih =>
    rw [yuleAlive, yuleAlive, ih (fun i hi => h i (by omega)),
      h (2*k+1) (by omega), h (2*k+2) (by omega)]

/-- Jump time `k+1` uses the coordinates already present at split `k`. -/
theorem yuleJump_congr {ω ω' : ℕ → ℝ} (k : ℕ)
    (h : ∀ i < 2*k+1, ω i = ω' i) : yuleJump ω (k+1) = yuleJump ω' (k+1) := by
  rw [yuleJump, yuleJump, yuleAlive_congr k h]

/-- A measurable function of a finite prefix is independent of every subsequent finite block. -/
theorem indepFun_fresh {lam : ℝ} (h0 : 0 < lam) {β : Type*} [MeasurableSpace β]
    {f : (ℕ → ℝ) → β} (hf : Measurable f) {n : ℕ}
    (hcongr : ∀ ω ω', (∀ i < n, ω i = ω' i) → f ω = f ω')
    {ι : Type*} (T : Finset ℕ) (g : ι → ℕ) (hg : ∀ i, g i ∈ T)
    (hT : ∀ j ∈ T, n ≤ j) :
    IndepFun f (fun ω i => ω (g i)) (yuleMeasure lam) := by
  classical
  let S := Finset.range n
  let fill (x : S → ℝ) (i : ℕ) : ℝ := if hi : i ∈ S then x ⟨i, hi⟩ else 0
  have hfill : Measurable fill := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ S
    · simpa only [fill, dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : S) :
        Measurable fun x : S → ℝ => x ⟨i, hi⟩)
    · simpa only [fill, dite_eq_right hi] using
        (measurable_const : Measurable fun _ : S → ℝ => (0 : ℝ))
  have hEq : (fun ω => f (fill (S.restrict ω))) = f := by
    funext ω
    apply hcongr
    intro i hi
    have hi' : i ∈ S := Finset.mem_range.mpr hi
    simp [fill, hi', Finset.restrict]
  let := isProbabilityMeasure_expMeasure h0
  have hcoord : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (yuleMeasure lam) :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun j hj hj' =>
    (Nat.not_lt_of_ge (hT j hj')) (Finset.mem_range.mp hj)
  have hind := (hcoord.indepFun_finset S T hd (fun i => measurable_pi_apply i)).comp
    (hf.comp hfill) (measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨g i, hg i⟩ : T))
  change IndepFun (fun ω : ℕ → ℝ => f (fill (S.restrict ω))) (fun ω i => ω (g i)) _ at hind
  rwa [hEq] at hind

private theorem ae_lifetime_ne {lam : ℝ} (h0 : 0 < lam)
    {f : (ℕ → ℝ) → ℝ} (hf : Measurable f) (j : ℕ)
    (hcongr : ∀ ω ω', (∀ i < j, ω i = ω' i) → f ω = f ω') :
    ∀ᵐ ω ∂yuleMeasure lam, f ω ≠ ω j := by
  let := isProbabilityMeasure_expMeasure h0
  let : NullSingletonClass (expMeasure lam) := by unfold expMeasure gammaMeasure; infer_instance
  let : IsProbabilityMeasure (yuleMeasure lam) := by unfold yuleMeasure; infer_instance
  have hind := (indepFun_fresh h0 hf hcongr ({j} : Finset ℕ) (fun _ : Unit => j)
    (by simp) (by simp)).comp measurable_id (measurable_pi_apply ())
  have hmap := hind.map_prod_eq_prod_map_map hf.aemeasurable
    (measurable_pi_apply j).aemeasurable
  change (yuleMeasure lam).map (fun ω => (f ω, ω j)) = _ at hmap
  rw [show (yuleMeasure lam).map (fun ω => ω j) = expMeasure lam from
    Measure.infinitePi_map_eval _ _] at hmap
  have hd : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun
    measurable_fst measurable_snd
  rw [ae_iff]
  push Not
  change yuleMeasure lam ((fun ω => (f ω, ω j)) ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0
  rw [← Measure.map_apply (hf.prodMk (measurable_pi_apply j)) hd, hmap]
  apply Measure.measure_prod_null_of_ae_null hd
  refine Filter.Eventually.of_forall fun x => ?_
  have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
    ext y
    exact eq_comm
  change expMeasure lam (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0
  rw [he, measure_singleton]

/-- Under positive rate all the individual lifetimes are strictly positive almost surely. -/
theorem ae_yuleLifetime_pos {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam, ∀ i, 0 < ω i := by
  let := isProbabilityMeasure_expMeasure h0
  rw [ae_all_iff]
  intro i
  have hc := cdf_expMeasure_eq h0 0
  rw [cdf_eq_real] at hc
  have hzero : expMeasure lam (Iic 0) = 0 := by
    have hz : (expMeasure lam).real (Iic 0) = 0 := by simpa using hc
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hz
    exact hz.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  push Not
  change yuleMeasure lam ((fun ω : ℕ → ℝ => ω i) ⁻¹' Iic 0) = 0
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic,
    show (yuleMeasure lam).map (fun ω => ω i) = expMeasure lam from
      Measure.infinitePi_map_eval _ _, hzero]

/-- Almost surely the live death times have no ties at any jump. -/
theorem ae_yuleAlive_nodup {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam, ∀ k, (yuleAlive ω k).Nodup := by
  rw [ae_all_iff]
  intro k
  induction k with
  | zero => exact Filter.Eventually.of_forall fun ω => by simp [yuleAlive]
  | succ k ih =>
    let J (ω : ℕ → ℝ) := yuleJump ω (k+1)
    have hJ : Measurable J := measurable_yuleJump _
    have hcross (j : ℕ) (hj : 2*k+1 ≤ j) :
        ∀ᵐ ω ∂yuleMeasure lam, ∀ i : ℕ,
          (yuleAlive ω k)[i]?.getD 0 - J ω ≠ ω j := by
      rw [ae_all_iff]
      intro i
      apply ae_lifetime_ne h0 ((measurable_yuleAlive_coord k i).fun_sub hJ) j
      intro ω ω' h
      rw [yuleAlive_congr k (fun i hi => h i (hi.trans_le hj)),
        show J ω = J ω' from yuleJump_congr k (fun i hi => h i (hi.trans_le hj))]
    have hnew := ae_lifetime_ne h0 (measurable_pi_apply (2*k+1)) (2*k+2)
      (fun _ _ h => h _ (by omega))
    filter_upwards [ih, hnew, hcross (2*k+1) (by omega), hcross (2*k+2) (by omega)]
      with ω hnod hnew h₁ h₂
    change (((yuleAlive ω k).erase (J ω)) ++ [J ω + ω (2*k+1), J ω + ω (2*k+2)]).Nodup
    refine List.nodup_append.mpr ⟨hnod.erase _, by simpa using hnew, ?_⟩
    intro a ha b hb he
    obtain ⟨i, hi, hia⟩ := exists_first (List.erase_subset ha)
    have ha' : (yuleAlive ω k)[i]?.getD 0 = a := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some, hia]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h₁ i (by rw [ha', he]; ring)
    · exact h₂ i (by rw [ha', he]; ring)

/-- Almost surely the consecutive jump times are strictly increasing. -/
theorem ae_strictMono_yuleJump {lam : ℝ} (h0 : 0 < lam) :
    ∀ᵐ ω ∂yuleMeasure lam, StrictMono (yuleJump ω) := by
  filter_upwards [ae_yuleLifetime_pos h0, ae_yuleAlive_nodup h0] with ω hp hn
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => exact hp 0
  | succ k =>
    have hm := (yuleJump_min_spec ω (k+1)).1
    change yuleJump ω (k+2) ∈ (yuleAlive ω k).erase (yuleJump ω (k+1)) ++
      [yuleJump ω (k+1) + ω (2*k+1), yuleJump ω (k+1) + ω (2*k+2)] at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he | he
    · refine lt_of_le_of_ne ((yuleJump_min_spec ω k).2 _ (List.erase_subset he)) ?_
      intro h
      rw [← h] at he
      exact (List.Nodup.not_mem_erase (hn k)) he
    · rw [he]; linarith [hp (2*k+1)]
    · rw [he]; linarith [hp (2*k+2)]

end ChaseEscape.Yule
