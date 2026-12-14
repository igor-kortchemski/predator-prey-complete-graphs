module

public import ChaseEscape.Yule.Inversion
import ChaseEscape.Calc.Exp
import ChaseEscape.Clocks.Prop12
import ChaseEscape.Clocks.Thm11
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The common probability space for the main limit theorems

Two independent Kendall streams supply the epochs of the birth process and the reversed
epochs of each death process. The rescaled gaps recover the clock law used by the finite
merge. The same two streams also give the almost-sure limits in Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ChaseEscape.Cp

/-- The two Kendall streams, with the infection stream first. -/
abbrev Space := (ℕ → ℝ) × (ℕ → ℝ)

/-- The product law of the independent Kendall streams. -/
noncomputable def commonMeasure : Measure Space := Y3.P.prod Y3.P

instance : IsProbabilityMeasure commonMeasure := by
  unfold commonMeasure
  infer_instance

/-- The initial exponential of the infection stream. -/
def B (ω : Space) : ℝ := ω.1 0

/-- The initial exponential of the recovery stream. -/
def X (ω : Space) : ℝ := ω.2 0

/-- The accumulated Poisson time in the infection stream. -/
def H (j : ℕ) (ω : Space) : ℝ := Y3.H j ω.1

/-- The accumulated Poisson time in the recovery stream. -/
def G (j : ℕ) (ω : Space) : ℝ := Y3.H j ω.2

/-- The infection sum starts at its initial exponential. -/
@[simp] theorem H_zero (ω : Space) : H 0 ω = B ω := Y3.H_zero ω.1

/-- The recovery sum starts at its initial exponential. -/
@[simp] theorem G_zero (ω : Space) : G 0 ω = X ω := Y3.H_zero ω.2

/-- The recovery epochs of equation (10). -/
noncomputable def rhoStar (j : ℕ) (ω : Space) : ℝ :=
  Real.log (G j ω / X ω)

/-- The reversed infection epochs of equation (10). -/
noncomputable def sigmaStar (lam : ℝ) (N k : ℕ) (ω : Space) : ℝ :=
  lam⁻¹ * Real.log (H N ω / H (N - k) ω)

/-- The successive Kendall gaps scaled by their respective rates. -/
noncomputable def scaledGaps (c : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (c * ((i : ℝ) + 1)) * Y3.Lgap c (i + 1) w

private theorem measurable_scaledGaps (c : ℝ) : Measurable (scaledGaps c) :=
  measurable_pi_iff.mpr fun i => measurable_const.mul (Y3.measurable_Lgap c (i + 1))

/-- The clock coordinates of all gaps, scaled to unit rate. The public definition of
`sigma` selects the appropriate interval of infection coordinates for each population size. -/
noncomputable def toClock (lam : ℝ) : Space → ClockSpace :=
  Prod.map (scaledGaps lam) (scaledGaps 1)

/-- The map from the coupled space to the clock coordinates is measurable. -/
@[fun_prop] theorem measurable_toClock (lam : ℝ) : Measurable (toClock lam) :=
  (measurable_scaledGaps lam).prodMap (measurable_scaledGaps 1)

private theorem expMeasure_map_mul {c : ℝ} (hc : 0 < c) :
    (expMeasure c).map (fun x => c * x) = expMeasure 1 := by
  rw [← Exp.expMeasure_one_map_div hc, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (fun x : ℝ => c * x) ∘ (fun x : ℝ => x / c) = id := by
    funext x
    change c * (x / c) = x
    rw [← mul_div_assoc, mul_div_cancel_left₀ x hc.ne']
  rw [hid, Measure.map_id]

private theorem map_scaledGaps {c : ℝ} (hc : 0 < c) :
    Y3.P.map (scaledGaps c) = Measure.infinitePi (fun _ : ℕ => expMeasure 1) := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hind : iIndepFun (fun i w => scaledGaps c w i) Y3.P :=
    (Y3.iIndepFun_Lgap hc).comp (fun i x => (c * ((i : ℝ) + 1)) * x)
      (fun _ => measurable_const.mul measurable_id)
  refine (hind.hasLaw_infinitePi (fun i => ?_) (measurable_scaledGaps c).aemeasurable).map_eq
  exact (⟨(measurable_const.mul measurable_id).aemeasurable,
    expMeasure_map_mul (show 0 < c * ((i : ℝ) + 1) by positivity)⟩ :
    HasLaw (fun x => (c * ((i : ℝ) + 1)) * x) _ _).comp (Y3.hasLaw_Lgap hc i)

/-- The rescaled Kendall gaps push the common measure forward to the clock law. -/
theorem map_toClock {lam : ℝ} (hlam : 0 < lam) :
    commonMeasure.map (toClock lam) = clockMeasure := by
  unfold commonMeasure toClock clockMeasure
  rw [← Measure.map_prod_map _ _ (measurable_scaledGaps lam) (measurable_scaledGaps 1),
    map_scaledGaps hlam, map_scaledGaps one_pos]

/-- Pullback along the rescaled Kendall gaps preserves the law of a measurable clock observable. -/
theorem map_clockObservable {α : Type*} [MeasurableSpace α] {lam : ℝ} (hlam : 0 < lam)
    {f : ClockSpace → α} (hf : Measurable f) :
    commonMeasure.map (f ∘ toClock lam) = clockMeasure.map f := by
  rw [← Measure.map_map hf (measurable_toClock lam), map_toClock hlam]

/-- A measurable clock event has the same probability on the common space. -/
theorem measure_clockEvent {lam : ℝ} (hlam : 0 < lam) {s : Set ClockSpace}
    (hs : MeasurableSet s) :
    commonMeasure (toClock lam ⁻¹' s) = clockMeasure s := by
  rw [← Measure.map_apply (measurable_toClock lam) hs, map_toClock hlam]

/-- At each population size, the coupled merge has the final-state law of the jump chain. -/
theorem map_mergeFinal {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    commonMeasure.map (mergeFinal lam N ∘ toClock lam) = (final lam N).toMeasure := by
  rw [map_clockObservable hlam (K1.measurable_mergeFinal lam N)]
  cases N with
  | zero =>
    change clockMeasure.map (fun _ => ((0, 1, 1) : State)) = (PMF.pure (0, 1, 1)).toMeasure
    rw [Measure.map_const, measure_univ, one_smul, PMF.toMeasure_pure]
  | succ N =>
    exact Clocks.mergeFinal_law_of_path_formula lam (N + 1)
      (Clocks.theorem1_1_proof lam hlam (N + 1) (Nat.succ_le_succ (Nat.zero_le N)))

/-- The rescaled clock map is measure preserving, so almost-sure clock statements pull back
to the common space. -/
theorem measurePreserving_toClock {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving (toClock lam) commonMeasure clockMeasure :=
  ⟨measurable_toClock lam, map_toClock hlam⟩

/-- The initial values have the joint law of two independent unit exponentials. -/
theorem map_initial :
    commonMeasure.map (fun ω => (B ω, X ω)) = (expMeasure 1).prod (expMeasure 1) := by
  let eval₀ := fun w : ℕ → ℝ => w 0
  change (Y3.P.prod Y3.P).map (Prod.map eval₀ eval₀) = _
  rw [← Measure.map_prod_map _ _ (measurable_pi_apply 0) (measurable_pi_apply 0),
    (Y3.hasLaw_kendallCoordinate 0).map_eq]

private theorem ae_fst {p : (ℕ → ℝ) → Prop} (hp : ∀ᵐ w ∂Y3.P, p w) :
    ∀ᵐ ω ∂commonMeasure, p ω.1 :=
  (measurePreserving_fst (μ := Y3.P) (ν := Y3.P)).quasiMeasurePreserving.ae hp

private theorem ae_snd {p : (ℕ → ℝ) → Prop} (hp : ∀ᵐ w ∂Y3.P, p w) :
    ∀ᵐ ω ∂commonMeasure, p ω.2 :=
  (measurePreserving_snd (μ := Y3.P) (ν := Y3.P)).quasiMeasurePreserving.ae hp

private theorem accumulated_pos {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (j : ℕ) : 0 < Y3.H j w := by
  induction j with
  | zero => simpa only [Y3.H_zero] using hw 0
  | succ j ih => rw [Y3.H_succ]; exact add_pos ih (hw _)

/-- Both accumulated times are positive at every index almost surely. -/
theorem ae_HG_pos : ∀ᵐ ω ∂commonMeasure, (∀ j, 0 < H j ω) ∧ (∀ j, 0 < G j ω) := by
  filter_upwards [ae_fst Y3.ae_pos, ae_snd Y3.ae_pos] with ω h₁ h₂
  exact ⟨accumulated_pos h₁, accumulated_pos h₂⟩

private theorem div_scaledGap {c : ℝ} (hc : 0 < c) (w : ℕ → ℝ) (i : ℕ) :
    scaledGaps c w i / (c * ((i : ℝ) + 1)) = Y3.Lgap c (i + 1) w := by
  have hi : c * ((i : ℝ) + 1) ≠ 0 := by positivity
  simp [scaledGaps, mul_comm _ (Y3.Lgap c (i + 1) w), hi]

/-- The recovery epochs of the model evaluated at the rescaled gaps agree with (10). -/
theorem ae_rho_toClock (lam : ℝ) :
    ∀ᵐ ω ∂commonMeasure, ∀ j, rho j (toClock lam ω) = rhoStar j ω := by
  filter_upwards [ae_snd (Y3.ae_Jyule_eq_sum 1)] with ω hω j
  rw [rho]
  change (∑ k ∈ Finset.range j, scaledGaps 1 ω.2 k / ((k : ℝ) + 1)) = _
  calc
    _ = ∑ k ∈ Finset.range j, Y3.Lgap 1 (k + 1) ω.2 :=
      Finset.sum_congr rfl fun k _ => by simpa only [one_mul] using div_scaledGap one_pos ω.2 k
    _ = rhoStar j ω := by simpa [Y3.Jyule, rhoStar, G, X] using (hω j).symm

/-- The death epochs of the model evaluated at the rescaled gaps agree with (10)
simultaneously for all population sizes and all indices. -/
theorem ae_sigma_toClock {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂commonMeasure, ∀ N k, sigma lam N k (toClock lam ω) = sigmaStar lam N k ω := by
  filter_upwards [ae_fst (Y3.ae_Jyule_eq_sum lam), ae_HG_pos] with ω hω hpos N k
  have hB : 0 < B ω := by simpa using hpos.1 0
  calc
    sigma lam N k (toClock lam ω) = ∑ m ∈ Finset.Ico (N - k) N, Y3.Lgap lam (m + 1) ω.1 :=
      Finset.sum_congr rfl fun m _ => div_scaledGap hlam ω.1 m
    _ = Y3.Jyule lam N ω.1 - Y3.Jyule lam (N - k) ω.1 := by
      rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le N k), ← hω N, ← hω (N - k)]
    _ = sigmaStar lam N k ω := by
      unfold sigmaStar Y3.Jyule
      change lam⁻¹ * Real.log (H N ω / B ω) - lam⁻¹ * Real.log (H (N - k) ω / B ω) = _
      rw [Real.log_div (hpos.1 N).ne' hB.ne', Real.log_div (hpos.1 (N - k)).ne' hB.ne',
        Real.log_div (hpos.1 N).ne' (hpos.1 (N - k)).ne']
      ring

/-- The two strong laws for the accumulated times. -/
theorem ae_HG_div :
    ∀ᵐ ω ∂commonMeasure, Tendsto (fun N => H N ω / (N : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun N => G N ω / (N : ℝ)) atTop (𝓝 1) := by
  filter_upwards [ae_fst Y3.ae_H_div, ae_snd Y3.ae_H_div] with ω h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem tendsto_log_centered {z : ℕ → ℝ} {b : ℝ}
    (hz : ∀ N, 0 < z N) (hb : 0 < b)
    (hdiv : Tendsto (fun N => z N / (N : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun N => Real.log (z N / b) - Real.log (N : ℝ)) atTop (𝓝 (-Real.log b)) := by
  have h := (Real.continuousAt_log (ne_of_gt (one_pos : (0 : ℝ) < 1))).tendsto.comp hdiv
  have h' := h.sub (tendsto_const_nhds (x := Real.log b) (f := atTop))
  simp only [Real.log_one, zero_sub] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Function.comp_apply, Real.log_div (hz N).ne' hn, Real.log_div (hz N).ne' hb.ne']
  ring

/-- The centered logarithmic epochs converge to the negative logarithms of the respective
initial exponentials, as in equation (11). -/
theorem ae_centered_epochs {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂commonMeasure,
      Tendsto (fun N => lam * sigmaStar lam N N ω - Real.log (N : ℝ)) atTop
        (𝓝 (-Real.log (B ω))) ∧
      Tendsto (fun N => rhoStar N ω - Real.log (N : ℝ)) atTop (𝓝 (-Real.log (X ω))) := by
  filter_upwards [ae_HG_pos, ae_HG_div] with ω hp ht
  have hB : 0 < B ω := by simpa using hp.1 0
  have hX : 0 < X ω := by simpa using hp.2 0
  refine ⟨?_, tendsto_log_centered hp.2 hX ht.2⟩
  simpa only [sigmaStar, Nat.sub_self, H_zero, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    using tendsto_log_centered hp.1 hB ht.1

/-- The ratio of the two exponentiated terminal epochs. -/
noncomputable def epochRatio (lam : ℝ) (N : ℕ) (ω : Space) : ℝ :=
  Real.exp (sigmaStar lam N N ω - rhoStar N ω)

private theorem epochRatio_factor (lam : ℝ) {ω : Space} {N : ℕ} (hN : 0 < N)
    (hH : 0 < H N ω) (hG : 0 < G N ω) (hB : 0 < B ω) (hX : 0 < X ω) :
    epochRatio lam N ω =
      (N : ℝ) ^ (lam⁻¹ - 1) *
        ((H N ω / (N : ℝ)) ^ lam⁻¹ * (X ω / B ω ^ lam⁻¹) / (G N ω / (N : ℝ))) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold epochRatio sigmaStar rhoStar
  rw [Nat.sub_self, H_zero, Real.exp_sub, Real.exp_log (div_pos hG hX),
    mul_comm lam⁻¹, ← Real.rpow_def_of_pos (div_pos hH hB),
    Real.div_rpow hH.le hB.le, Real.rpow_sub hn, Real.rpow_one,
    Real.div_rpow hH.le hn.le]
  field_simp

private theorem ae_epochRatio_factor (lam : ℝ) :
    ∀ᵐ ω ∂commonMeasure, ∃ f : ℕ → ℝ,
      Tendsto f atTop (𝓝 (X ω / B ω ^ lam⁻¹)) ∧ 0 < X ω / B ω ^ lam⁻¹ ∧
      (fun N : ℕ => (N : ℝ) ^ (lam⁻¹ - 1) * f N) =ᶠ[atTop] (fun N => epochRatio lam N ω) := by
  filter_upwards [ae_HG_pos, ae_HG_div] with ω hp ht
  have hB : 0 < B ω := by simpa using hp.1 0
  have hX : 0 < X ω := by simpa using hp.2 0
  refine ⟨fun N => (H N ω / (N : ℝ)) ^ lam⁻¹ * (X ω / B ω ^ lam⁻¹) /
    (G N ω / (N : ℝ)), ?_, by positivity, ?_⟩
  · have h := (ht.1.rpow_const (p := lam⁻¹) (Or.inl one_ne_zero)).mul_const
        (X ω / B ω ^ lam⁻¹)
    simpa only [Pi.div_def, Real.one_rpow, one_mul, div_one] using h.div ht.2 one_ne_zero
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (epochRatio_factor lam hN (hp.1 N) (hp.2 N) hB hX).symm

/-- Below criticality the ratio of terminal epochs on the exponential scale diverges. -/
theorem ae_epochRatio_subcritical {lam : ℝ} (hlam : 0 < lam) (hcrit : lam < 1) :
    ∀ᵐ ω ∂commonMeasure, Tendsto (fun N => epochRatio lam N ω) atTop atTop := by
  have hexp : 0 < lam⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hlam).2 hcrit)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (lam⁻¹ - 1)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  filter_upwards [ae_epochRatio_factor lam] with ω ⟨f, hf, hpos, heq⟩
  apply Tendsto.congr' heq
  apply tendsto_atTop_mono' atTop _ (hpow.atTop_mul_const (half_pos hpos))
  filter_upwards [hf.eventually (Ioi_mem_nhds (half_lt_self hpos))] with N hN
  exact mul_le_mul_of_nonneg_left hN.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- At criticality the ratio of terminal epochs on the exponential scale tends to `X/B`. -/
theorem ae_epochRatio_critical :
    ∀ᵐ ω ∂commonMeasure,
      Tendsto (fun N => epochRatio 1 N ω) atTop (𝓝 (X ω / B ω)) := by
  filter_upwards [ae_epochRatio_factor 1] with ω ⟨f, hf, _, heq⟩
  have hEq : f =ᶠ[atTop] (fun N => epochRatio 1 N ω) := by
    simpa only [inv_one, sub_self, Real.rpow_zero, one_mul] using heq
  simpa only [inv_one, Real.rpow_one] using hf.congr' hEq

/-- Above criticality the ratio of terminal epochs on the exponential scale tends to zero. -/
theorem ae_epochRatio_supercritical {lam : ℝ} (hcrit : 1 < lam) :
    ∀ᵐ ω ∂commonMeasure, Tendsto (fun N => epochRatio lam N ω) atTop (𝓝 0) := by
  have hlam := zero_lt_one.trans hcrit
  have hexp : 0 < 1 - lam⁻¹ := sub_pos.mpr ((inv_lt_one₀ hlam).2 hcrit)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (lam⁻¹ - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  filter_upwards [ae_epochRatio_factor lam] with ω ⟨f, hf, _, heq⟩
  simpa only [zero_mul] using (hpow.mul hf).congr' heq

end ChaseEscape.Cp
