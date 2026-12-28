module
public import Maximum
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

private theorem projection_le_of_setIntegral {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f P) (C : ℝ)
    (h : ∀ s : Set Ω, MeasurableSet[m] s → (∫ ω in s, f ω ∂P) ≤ C*(P.real s)) :
    P[f|m] ≤ᵐ[P] fun _ => C := by
  let g := P[f|m]
  let S := {ω | C < g ω}
  have hgm : StronglyMeasurable[m] g := stronglyMeasurable_condExp
  have hS : MeasurableSet[m] S := measurableSet_lt measurable_const hgm.measurable
  have hS' := hm S hS
  change ∀ᵐ ω ∂P, g ω ≤ C
  rw [ae_iff]
  by_contra! hn
  have hne : P S ≠ 0 := by simpa only [not_le,S] using hn
  have hPos : 0 < ∫ ω in S, g ω - C ∂P := by
    have hnn : 0 ≤ᵐ[P.restrict S] (fun ω => g ω-C) := by
      filter_upwards [ae_restrict_mem hS'] with ω hω
      exact sub_nonneg.mpr hω.le
    refine (setIntegral_pos_iff_support_of_nonneg_ae hnn
      (integrable_condExp.sub (integrable_const _)).integrableOn).mpr ?_
    have he : Function.support (fun ω => g ω-C) ∩ S = S := by
      ext ω
      exact ⟨fun hh => hh.2,fun hh => ⟨(sub_pos.mpr hh).ne',hh⟩⟩
    rw [he]
    exact bot_lt_iff_ne_bot.mpr hne
  have hC := h S hS
  rw [integral_sub (integrable_condExp.integrableOn) (integrable_const _).integrableOn,
    setIntegral_condExp hm hf hS, setIntegral_const,smul_eq_mul,mul_comm (P.real S)] at hPos
  linarith only [hC,hPos]

private theorem integral_projection_indicator_le {D : Trial} {a b : Level}
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hab : a < b)
    {v : Field D.N} (hv : ‖v‖ ≤ 1) {U : ℝ} (hU : 0 < U) (k : ℕ)
    {E : Set (Point D)} (hE : MeasurableSet[past D a] E) :
    let A := {ω : Point D | U < |⟪v,residual D b ω⟫_ℝ|}
    (∫ ω in E, A.indicator (fun _ => (1:ℝ)) ω ∂law D) ≤
      (10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k) * (law D).real E := by
  let A := {ω : Point D | U < |⟪v,residual D b ω⟫_ℝ|}
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_const.inner (𝕜 := ℝ) (residualMeas hN hρ b)).abs
  have hV : Measurable[past D a] (fun _ : Point D => v) := measurable_const
  have hp := projectedMoment hN hρ hab hV hE k
  have hi := (projIntegrable hN hρ hV b k).div_const ((U^2)^k)
  have hC : (∫ ω in E, A.indicator (fun _ => (1:ℝ)) ω ∂law D) ≤
      ∫ ω in E, Exit.proj v (residual D b ω)^k / (U^2)^k ∂law D :=
    integral_mono ((integrable_const (1:ℝ)).indicator hA).integrableOn hi.integrableOn
      (fun ω => by
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        apply (le_div_iff₀ (pow_pos (sq_pos_of_pos hU) k)).mpr
        rw [one_mul]
        have h' : U < |⟪v,residual D b ω⟫_ℝ| := h
        have hv' : 0 < ‖v‖ := by
          rw [norm_pos_iff]
          intro hz
          rw [hz,inner_zero_left,abs_zero] at h'
          linarith only [hU,h']
        have hle : U ≤ |⟪v,residual D b ω⟫_ℝ|/‖v‖ :=
          (le_div_iff₀ hv').mpr ((mul_le_of_le_one_right hU.le hv).trans h'.le)
        unfold Exit.proj
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hU.le hle 2) k
      · rw [indicator_of_notMem h]
        unfold Exit.proj
        positivity)
  rw [integral_div] at hC
  exact hC.trans ((div_le_div_of_nonneg_right hp (pow_nonneg (sq_nonneg _) _)).trans_eq (by ring))

theorem conditional_projection_tail {D : Trial} {a b : Level}
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hab : a < b)
    {v : Field D.N} (hv : ‖v‖ ≤ 1) {U : ℝ} (hU : 0 < U) (k : ℕ) :
    let A := {ω : Point D | U < |⟪v,residual D b ω⟫_ℝ|}
    (law D)[A.indicator (fun _ => (1:ℝ)) | past D a] ≤ᵐ[law D]
      fun _ => 10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k := by
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let A := {ω : Point D | U < |⟪v,residual D b ω⟫_ℝ|}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_const.inner (𝕜 := ℝ) (residualMeas hN hρ b)).abs
  exact projection_le_of_setIntegral (pastLe hN hρ a) ((integrable_const _).indicator hA) _
    (fun _ hE => integral_projection_indicator_le hN hρ hab hv hU k hE)

end
end SKSharp.Path
