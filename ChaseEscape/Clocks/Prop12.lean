module

public import ChaseEscape.Clocks.Merge

/-! Proposition 1.2 for the merged clock process. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open ChaseEscape.K1 ChaseEscape.K2

namespace ChaseEscape.Clocks

private theorem sbar_le (lam : ℝ) (N : ℕ) (t : ℝ) (ω : ClockSpace) :
    sbar lam N t ω ≤ N := by
  classical
  have h := Finset.card_filter_le (Finset.Icc 1 N) (fun i => sigma lam N i ω ≤ t)
  simpa only [sbar, Nat.card_Icc, Nat.add_sub_cancel] using h

private theorem final_s {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) :
    S (mergeFinal lam N ω) = N - sbar lam N (stopTime lam N ω) ω := by
  rw [mergeFinal_at_stop hlam hω]
  rfl

private theorem final_r {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) :
    R (mergeFinal lam N ω) = rProc (stopTime lam N ω) ω := by
  rw [mergeFinal_at_stop hlam hω]
  rfl

private theorem sbar_mono {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) {t u : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t ≤ u) :
    sbar lam N t ω ≤ sbar lam N u ω := by
  apply (le_sbar_iff hlam hω hu (sbar_le lam N t ω)).mpr
  exact ((le_sbar_iff hlam hω ht (sbar_le lam N t ω)).mp le_rfl).trans htu

private theorem no_crossing_counts {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) (h : ¬ ∃ i, Crosses lam N ω i) :
    stopTime lam N ω = sigma lam N N ω ∧ sbar lam N (stopTime lam N ω) ω = N := by
  have hT := stopTime_of_no_crossing (ω := ω) h
  refine ⟨hT, ?_⟩
  rcases counts_at_stop hlam hω with hj | ⟨hj, hk⟩
  · exact hj
  · exfalso
    apply h
    have ht := (stopTime_bounds hlam hω).1
    have hb : rho (sbar lam N (stopTime lam N ω) ω + 1) ω ≤ stopTime lam N ω :=
      (le_birthCount_iff hω ht _).mp (by omega)
    have hd : stopTime lam N ω < sigma lam N (sbar lam N (stopTime lam N ω) ω + 1) ω := by
      apply lt_of_not_ge
      intro hd
      have := (le_sbar_iff hlam hω ht (by omega : sbar lam N (stopTime lam N ω) ω + 1 ≤ N)).mpr hd
      omega
    exact ⟨_, ⟨by omega, by omega, hb.trans_lt hd⟩⟩

private theorem extinction_iff_no_crossing {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) :
    S (mergeFinal lam N ω) = 0 ↔ ¬ ∃ i, Crosses lam N ω i := by
  constructor
  · intro hs hc
    classical
    have hT := stopTime_of_crossing hlam hω hc
    have hcross := Nat.find_spec hc
    have hlt : stopTime lam N ω < sigma lam N N ω := by
      rw [hT]
      exact hcross.2.2.trans_le ((sigma_strictMonoOn hlam N hω.death_pos).monotoneOn
        hcross.2.1 (by simp) hcross.2.1)
    have hj : sbar lam N (stopTime lam N ω) ω = N := by
      have hjle := sbar_le lam N (stopTime lam N ω) ω
      rw [final_s hlam hω] at hs
      omega
    have hd := (le_sbar_iff hlam hω (stopTime_bounds hlam hω).1 le_rfl).mp hj.ge
    exact (not_le_of_gt hlt) hd
  · intro h
    rw [final_s hlam hω, (no_crossing_counts hlam hω h).2]
    simp

private theorem no_crossing_global {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hN : 1 ≤ N) (hω : Good lam N ω) (h : ¬ ∃ i, Crosses lam N ω i) :
    ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 := by
  intro t ht
  have hT := (no_crossing_counts hlam hω h).1
  by_cases htt : t < stopTime lam N ω
  · have hb := (counts_before hlam hω ht.1 htt).2
    omega
  · have htT : t = stopTime lam N ω :=
      le_antisymm (by simpa only [hT] using ht.2) (le_of_not_gt htt)
    subst t
    have hj := (no_crossing_counts hlam hω h).2
    rw [hj]
    have hlt : stopTime lam N ω < rho N ω := by
      have hn : sigma lam N N ω ≤ rho N ω := by
        by_contra! hn
        exact h ⟨N, hN, le_rfl, hn⟩
      rw [hT]
      exact lt_of_le_of_ne hn (hω.no_ties N N (by omega))
    by_contra! hr
    have hb : rho (N + 1) ω ≤ stopTime lam N ω :=
      (le_birthCount_iff hω (stopTime_bounds hlam hω).1 (N + 1)).mp (by omega)
    exact (not_le_of_gt (hlt.trans_le ((rho_strictMono hω.birth_pos).monotone (Nat.le_succ N)))) hb

private theorem crossing_not_global {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) {i : ℕ} (hi : Crosses lam N ω i) :
    ¬ ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 := by
  intro hg
  have hc : ∃ j, Crosses lam N ω j := ⟨i, hi⟩
  have hs : S (mergeFinal lam N ω) ≠ 0 := by
    intro hs
    exact (not_not_intro hc) ((extinction_iff_no_crossing hlam hω).mp hs)
  have hj : sbar lam N (stopTime lam N ω) ω ≠ N := by
    intro hj
    have hjle := sbar_le lam N (stopTime lam N ω) ω
    rw [final_s hlam hω] at hs
    omega
  obtain ⟨hjN, hk⟩ := (counts_at_stop hlam hω).resolve_left hj
  have hT := stopTime_bounds hlam hω
  have hTi : stopTime lam N ω ≤ rho i ω := stopTime_le_of_crossing hlam hω hi
  have htN : rho i ω ≤ sigma lam N N ω :=
    hi.2.2.le.trans ((sigma_strictMonoOn hlam N hω.death_pos).monotoneOn
      hi.2.1 (by simp) hi.2.1)
  have h := hg (stopTime lam N ω) ⟨hT.1, hTi.trans htN⟩
  omega

private theorem event_pointwise {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hN : 1 ≤ N) (hω : Good lam N ω) :
    S (mergeFinal lam N ω) = 0 ↔
      ∀ t ∈ Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1 := by
  rw [extinction_iff_no_crossing hlam hω]
  exact ⟨no_crossing_global hlam hN hω,
    fun h hc => crossing_not_global hlam hω hc.choose_spec h⟩

private theorem stopTime_isLeast_violation {lam : ℝ} {N : ℕ} {ω : ClockSpace}
    (hlam : 0 < lam) (hω : Good lam N ω) (hc : ∃ i, Crosses lam N ω i) :
    IsLeast {t : ℝ | 0 ≤ t ∧ sbar lam N t ω + 1 < rProc t ω} (stopTime lam N ω) := by
  have hj : sbar lam N (stopTime lam N ω) ω ≠ N := by
    intro hj
    apply not_not_intro hc
    apply (extinction_iff_no_crossing hlam hω).mp
    rw [final_s hlam hω, hj]
    simp
  obtain ⟨hjN, hk⟩ := (counts_at_stop hlam hω).resolve_left hj
  refine ⟨⟨(stopTime_bounds hlam hω).1, by omega⟩, ?_⟩
  rintro t ⟨ht, hviol⟩
  apply le_of_not_gt
  intro htT
  have := (counts_before hlam hω ht htT).2
  omega

/-- Proposition 1.2 (i), the almost-everywhere event equality. -/
theorem proposition1_2_i_event (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    {ω | S (mergeFinal lam N ω) = 0} =ᵐ[clockMeasure]
      {ω | ∀ t ∈ Set.Icc 0 (sigma lam N N ω), rProc t ω ≤ sbar lam N t ω + 1} := by
  filter_upwards [ae_good lam N] with ω hω
  apply propext
  exact event_pointwise h0 hN hω

/-- Proposition 1.2 (ii). -/
theorem proposition1_2_ii_proof (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, S (mergeFinal lam N ω) = 0 →
      stopTime lam N ω = sigma lam N N ω ∧
      I (mergeFinal lam N ω) = N + 2 - rProc (sigma lam N N ω) ω ∧
      R (mergeFinal lam N ω) = rProc (sigma lam N N ω) ω := by
  have _hN := hN
  filter_upwards [ae_good lam N] with ω hω
  intro hs
  have hc := (extinction_iff_no_crossing h0 hω).mp hs
  obtain ⟨hT, hj⟩ := no_crossing_counts h0 hω hc
  have hf := mergeFinal_at_stop h0 hω (ω := ω)
  rw [hT] at hf
  refine ⟨hT, ?_, ?_⟩
  · rw [hf]
    simp only [I]
    have hz : sN lam N (sigma lam N N ω) ω = 0 := by
      rw [hT] at hj
      simp only [sN, hj, Nat.sub_self]
    rw [hz]
    omega
  · rw [hf]
    rfl

/-- Proposition 1.2 (iii). -/
theorem proposition1_2_iii_proof (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, S (mergeFinal lam N ω) ≠ 0 →
      stopTime lam N ω = sInf {t : ℝ | 0 ≤ t ∧ sbar lam N t ω + 1 < rProc t ω} ∧
      S (mergeFinal lam N ω) = sN lam N (stopTime lam N ω) ω ∧
      S (mergeFinal lam N ω) = N + 2 - rProc (stopTime lam N ω) ω ∧
      I (mergeFinal lam N ω) = 0 ∧
      R (mergeFinal lam N ω) = rProc (stopTime lam N ω) ω ∧
      ∀ t : ℝ, 0 ≤ t → t < stopTime lam N ω →
        sN lam N (rho N ω) ω ≤ S (mergeFinal lam N ω) ∧
          S (mergeFinal lam N ω) ≤ sN lam N t ω := by
  have _hN := hN
  classical
  filter_upwards [ae_good lam N] with ω hω
  intro hs
  have hc : ∃ i, Crosses lam N ω i := by
    by_contra h
    exact hs ((extinction_iff_no_crossing h0 hω).mpr h)
  have hstop := (stopTime_isLeast_violation h0 hω hc).csInf_eq.symm
  have hf := mergeFinal_at_stop h0 hω (ω := ω)
  have hj : sbar lam N (stopTime lam N ω) ω ≠ N := by
    intro hj
    apply hs
    rw [final_s h0 hω, hj]
    simp
  obtain ⟨hjN, hk⟩ := (counts_at_stop h0 hω).resolve_left hj
  have hT0 := (stopTime_bounds h0 hω).1
  have hTN : stopTime lam N ω ≤ rho N ω := by
    rw [stopTime_of_crossing h0 hω hc]
    exact (rho_strictMono hω.birth_pos).monotone (Nat.find_spec hc).2.1
  refine ⟨hstop, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    rfl
  · rw [hf]
    simp only [S, sN]
    omega
  · rw [hf]
    simp only [I, sN]
    omega
  · exact final_r h0 hω
  · intro t ht htT
    have hr0 : 0 ≤ rho N ω := by
      simpa only [rho_zero] using (rho_strictMono hω.birth_pos).monotone (Nat.zero_le N)
    have hlow := sbar_mono h0 hω hT0 hr0 hTN
    have hupp := sbar_mono h0 hω ht hT0 htT.le
    rw [final_s h0 hω]
    simp only [sN]
    omega

/-- Proposition 1.2 (iv). -/
theorem proposition1_2_iv_proof (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂clockMeasure, R (mergeFinal lam N ω) ≤ rProc (sigma lam N N ω) ω := by
  have _hN := hN
  filter_upwards [ae_good lam N] with ω hω
  have hT := stopTime_bounds h0 hω
  have hN0 : 0 ≤ sigma lam N N ω := by
    simpa only [sigma_zero] using (sigma_strictMonoOn h0 N hω.death_pos).monotoneOn
      (Nat.zero_le N) (by simp) (Nat.zero_le N)
  have hb := (le_birthCount_iff hω hT.1 (rProc (stopTime lam N ω) ω - 1)).mp le_rfl
  have hb' := (le_birthCount_iff hω hN0 (rProc (stopTime lam N ω) ω - 1)).mpr
    (hb.trans hT.2)
  have hr : 1 ≤ rProc (stopTime lam N ω) ω := by unfold rProc; omega
  have hr' : 1 ≤ rProc (sigma lam N N ω) ω := by unfold rProc; omega
  rw [final_r h0 hω]
  omega

private noncomputable def chainPaths (lam : ℝ) (x : State) :
    (n : ℕ) → PMF (Fin (n + 1) → State)
  | 0 => PMF.pure (fun _ => x)
  | n + 1 => (chainPaths lam x n).bind fun w =>
      (step lam (w (Fin.last n))).map (fun y => Fin.snoc w y)

private theorem chainPaths_map_last (lam : ℝ) (x : State) (n : ℕ) :
    (chainPaths lam x n).map (fun w => w (Fin.last n)) = stepIter lam n x := by
  induction n with
  | zero => rw [chainPaths, PMF.pure_map]; rfl
  | succ n ih =>
      calc
        (chainPaths lam x (n + 1)).map (fun w => w (Fin.last (n + 1))) =
            ((chainPaths lam x n).map (fun w => w (Fin.last n))).bind (step lam) := by
              rw [chainPaths, PMF.map_bind, PMF.bind_map]
              simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
              congr 1
              funext w
              change PMF.map id (step lam (w (Fin.last n))) = step lam (w (Fin.last n))
              exact PMF.map_id _
        _ = stepIter lam (n + 1) x := by rw [ih]; rfl

private theorem chainPaths_apply (lam : ℝ) (x : State) (n : ℕ)
    (w : Fin (n + 1) → State) :
    chainPaths lam x n w = (if w 0 = x then 1 else 0) *
      ∏ i : Fin n, step lam (w i.castSucc) (w i.succ) := by
  induction n with
  | zero =>
      have hw : w = (fun _ => x) ↔ w 0 = x := by
        constructor
        · intro h; rw [h]
        · intro h; funext i; have : i = 0 := Fin.eq_zero i; subst i; exact h
      by_cases h : w 0 = x
      · have he : w = fun _ => x := hw.mpr h
        subst w
        simp [chainPaths]
      · have he : w ≠ (fun _ => x) := fun he => h (hw.mp he)
        simp [chainPaths, PMF.pure_apply, he, h]
  | succ n ih =>
      rw [← Fin.snoc_init_self w, chainPaths, PMF.bind_apply]
      have hmap (u : Fin (n + 1) → State) :
          (step lam (u (Fin.last n))).map (Fin.snoc u)
            (Fin.snoc (Fin.init w) (w (Fin.last (n + 1)))) =
          if Fin.init w = u then step lam (u (Fin.last n)) (w (Fin.last (n + 1))) else 0 := by
        by_cases hu : Fin.init w = u
        · subst u
          rw [PMF.map_apply, tsum_eq_single (w (Fin.last (n + 1)))]
          · simp
          · intro z hz
            have he : w ≠ Fin.snoc (Fin.init w) z := by
              intro he
              apply hz
              have he' := congrFun he (Fin.last (n + 1))
              simpa only [Fin.snoc_last] using he'.symm
            simp [he]
        · have he (z : State) : w ≠ Fin.snoc u z := by
            intro he
            apply hu
            have he' := congrArg Fin.init he
            simpa only [Fin.init_snoc] using he'
          simp [PMF.map_apply, he, hu]
      simp_rw [hmap]
      rw [tsum_eq_single (Fin.init w)]
      · rw [ih]
        simp only [Fin.snoc_castSucc, Fin.prod_univ_castSucc]
        have hw (i : Fin n) : Fin.init w i.succ = w i.castSucc.succ := by
          calc
            Fin.init w i.succ = Fin.snoc (Fin.init w) (w (Fin.last (n + 1)))
                i.succ.castSucc := by rw [Fin.snoc_castSucc]
            _ = w i.succ.castSucc := by rw [Fin.snoc_init_self]
            _ = w i.castSucc.succ := by congr 1
        simp_rw [hw]
        have hw0 : Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) 0 = Fin.init w 0 := by
          change Fin.snoc (Fin.init w) (w (Fin.last (n + 1)))
            (0 : Fin (n + 1)).castSucc = Fin.init w 0
          rw [Fin.snoc_castSucc]
        have hwN : Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) (Fin.last n).succ =
            w (Fin.last (n + 1)) := by
          rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl, Fin.snoc_last]
        have hws (i : Fin n) : Fin.snoc (Fin.init w) (w (Fin.last (n + 1)))
            i.castSucc.succ = w i.castSucc.succ := by
          rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
          rfl
        simp_rw [hws]
        rw [hw0, hwN]
        simp
      · intro u hu
        simp [Ne.symm hu]


/-- The padded merge path as a finite function. -/
private noncomputable def paddedPath (lam : ℝ) (N : ℕ) (ω : ClockSpace) :
    Fin (2 * N + 1) → State := fun n => mergePath lam N n ω

private theorem measurable_paddedPath (lam : ℝ) (N : ℕ) :
    Measurable (paddedPath lam N) := by
  exact Measurable.of_eval fun n => measurable_mergePath lam N n

/-- Extend a finite path by a constant outside its index range. -/
private def extendPath {n : ℕ} (x : State) (w : Fin (n + 1) → State) (k : ℕ) : State :=
  if h : k < n + 1 then w ⟨k, h⟩ else x

/-- The per-path formula of Theorem 1.1 determines the law of the merge's final state. -/
theorem mergeFinal_law_of_path_formula (lam : ℝ) (N : ℕ)
    (hpath : ∀ w : ℕ → State,
      clockMeasure {ω | ∀ n ≤ 2 * N, mergePath lam N n ω = w n} =
        (if w 0 = (N, 1, 1) then 1 else 0) *
          ∏ n ∈ Finset.range (2 * N), step lam (w n) (w (n + 1))) :
    clockMeasure.map (mergeFinal lam N) = (final lam N).toMeasure := by
  have hmerge : clockMeasure.map (paddedPath lam N) =
      (chainPaths lam (N, 1, 1) (2 * N)).toMeasure := by
    apply MeasureTheory.Measure.ext_of_singleton
    intro w
    rw [Measure.map_apply (measurable_paddedPath lam N) (MeasurableSet.singleton w),
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton w), chainPaths_apply]
    have he : paddedPath lam N ⁻¹' {w} = {ω | ∀ n ≤ 2 * N,
        mergePath lam N n ω = extendPath (N, 1, 1) w n} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h n hn
        have hi := congrFun h ⟨n, Nat.lt_succ_of_le hn⟩
        simpa [paddedPath, extendPath, Nat.lt_succ_of_le hn] using hi
      · intro h
        funext i
        have hi := h i (Nat.le_of_lt_succ i.isLt)
        simpa [paddedPath, extendPath, i.isLt] using hi
    rw [he, hpath]
    congr 1
    · rw [← Fin.prod_univ_eq_prod_range (fun n =>
        step lam (extendPath (N, 1, 1) w n) (extendPath (N, 1, 1) w (n + 1)))]
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.val + 1 < 2 * N + 1 := Nat.succ_lt_succ i.isLt
      simp [extendPath, hi]
      congr 2
  calc
    clockMeasure.map (mergeFinal lam N) =
        (clockMeasure.map (paddedPath lam N)).map (fun w => w (Fin.last (2 * N))) := by
      rw [Measure.map_map Measurable.of_discrete (measurable_paddedPath lam N)]
      rfl
    _ = (chainPaths lam (N, 1, 1) (2 * N)).toMeasure.map
        (fun w => w (Fin.last (2 * N))) := by rw [hmerge]
    _ = ((chainPaths lam (N, 1, 1) (2 * N)).map
        (fun w => w (Fin.last (2 * N)))).toMeasure :=
      PMF.toMeasure_map _ _ Measurable.of_discrete
    _ = (stepIter lam (2 * N) (N, 1, 1)).toMeasure := by rw [chainPaths_map_last]
    _ = (final lam N).toMeasure := rfl

/-- Proposition 1.2 (i), probability clause, conditional on the final-state law. -/
theorem proposition1_2_i_of_law (lam : ℝ) (h0 : 0 < lam) (N : ℕ) (hN : 1 ≤ N)
    (h : clockMeasure.map (mergeFinal lam N) = (final lam N).toMeasure) :
    prob lam N Eext =
      clockMeasure.real {ω | ∀ t ∈ Set.Icc 0 (sigma lam N N ω),
        rProc t ω ≤ sbar lam N t ω + 1} := by
  rw [← measureReal_congr (proposition1_2_i_event lam h0 N hN)]
  unfold prob finalLaw Eext
  change (final lam N).toMeasure.real {x | S x = 0} = _
  rw [← h]
  simp only [Measure.real, Measure.map_apply (measurable_mergeFinal lam N)
    MeasurableSet.of_discrete]
  rfl


end ChaseEscape.Clocks
