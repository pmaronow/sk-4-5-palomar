module
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace SKUpper

theorem setIntegral_eq_on_entry_noise_join_of_fiber
    {Ω A W : Type} [m : MeasurableSpace Ω] [mA : MeasurableSpace A] [mW : MeasurableSpace W]
    (P : Measure Ω) (μ : Measure A) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (entry : Ω → A) (noise : Ω → W)
    (law : HasLaw (fun x => (entry x, noise x)) (μ.prod ν) P)
    (f g : A × W → ℝ) (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν))
    (H : MeasurableSpace W) (hH : H ≤ mW)
    (hpair : ∀ a B, MeasurableSet[H] B →
      @MeasureTheory.integral W ℝ _ _ mW (@Measure.restrict W mW ν B) (fun w => f (a, w)) =
        @MeasureTheory.integral W ℝ _ _ mW (@Measure.restrict W mW ν B) (fun w => g (a, w)))
    (S : Set Ω) (hS : MeasurableSet[mA.comap entry ⊔ H.comap noise] S) :
    (∫ x in S, f (entry x, noise x) ∂P) = ∫ x in S, g (entry x, noise x) ∂P := by
  let : MeasurableSpace W := mW
  let pair (x : Ω) := (entry x, noise x)
  have hcomap : (mA.prod H).comap pair = mA.comap entry ⊔ H.comap noise := by
    rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp]
    rfl
  rw [← hcomap] at hS
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS
  have hprod : mA.prod H ≤ mA.prod mW := by
    unfold MeasurableSpace.prod
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono hH)
  have hTm : MeasurableSet[mA.prod mW] T := hprod T hT
  have hsection (a : A) : MeasurableSet[H] ((Prod.mk a : W → A × W) ⁻¹' T) :=
    @measurable_prodMk_left A W mA H a T hT
  have transfer (k : A × W → ℝ) (hk : Integrable k (μ.prod ν)) :
      (∫ x in pair ⁻¹' T, k (pair x) ∂P) = ∫ z in T, k z ∂(μ.prod ν) := by
    rw [← law.map_eq] at hk ⊢
    exact (setIntegral_map hTm hk.aestronglyMeasurable law.aemeasurable).symm
  have hpair' : (∫ z in T, f z ∂(μ.prod ν)) = ∫ z in T, g z ∂(μ.prod ν) := by
    rw [← integral_indicator hTm, ← integral_indicator hTm,
      integral_prod _ (hf.indicator hTm), integral_prod _ (hg.indicator hTm)]
    apply integral_congr_ae
    refine .of_forall fun a => ?_
    have hex (k : A × W → ℝ) :
        (fun w => T.indicator k (a, w)) =
          ((Prod.mk a : W → A × W) ⁻¹' T).indicator (fun w => k (a, w)) := by
      funext w
      by_cases hw : (a, w) ∈ T <;> simp [hw]
    change MeasureTheory.integral ν (fun w => T.indicator f (a, w)) =
      MeasureTheory.integral ν (fun w => T.indicator g (a, w))
    rw [hex f, hex g, integral_indicator (hH _ (hsection a)), integral_indicator (hH _ (hsection a))]
    exact hpair a _ (hsection a)
  exact (transfer f hf).trans (hpair'.trans (transfer g hg).symm)

end SKUpper
