module
public import UQCutoffKernel
public import HeatCubicNativeArm
public import EnergyConditionalPrediction
public import PathPartner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Thermal CompactShape Cubic
open scoped Classical InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem draw_overlap_mean (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    ∀ᵐ ω ∂Path.law D, ∀ σ : Configuration D.N,
      (∫ τ, QuantitativePaper.overlap D.N σ τ ∂Path.draw D p ω) =
        ⟪Path.unitSpin D σ,Path.x D p ω⟫_ℝ := by
  let P := Path.law D
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hi : Integrable (Path.spin D) P := Integrable.of_bound (Energy.spin_measurable D).aestronglyMeasurable 1
    (.of_forall fun ω => (Path.spinNorm D ω).le)
  have h (σ : Configuration D.N) : ∀ᵐ ω ∂P,
      (∫ τ, QuantitativePaper.overlap D.N σ τ ∂Path.draw D p ω) =
        ⟪Path.unitSpin D σ,Path.x D p ω⟫_ℝ := by
    have hh := (innerSL ℝ (Path.unitSpin D σ)).comp_condExp_comm (μ := P) (m := Path.past D p) hi
    have he : (innerSL ℝ (Path.unitSpin D σ)) ∘ Path.spin D =
        fun ω : Path.Point D => QuantitativePaper.overlap D.N σ ω.2 := by
      funext ω
      exact Path.spin_overlap D σ ω.2
    rw [he] at hh
    filter_upwards [Path.draw_cond hN hρ p (QuantitativePaper.overlap D.N σ),hh,
      Energy.spin_condExp D hN hρ p] with ω hD hω hS
    exact hD.trans (hω.symm.trans (congrArg _ hS))
  exact ae_all_iff.mpr h

def exteriorOverlapTest (D : Trial) (T : CompactShape X) (x : X) (σ : Configuration D.N)
    (c : ℝ) (z : Outcome (Configuration D.N) T) : ℝ :=
  QuantitativePaper.overlap D.N σ (readName T z x)-c

theorem native_arm_overlap_mean (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : Level) (T : CompactShape X) (t : clocks T) (hT : clockOrdered p T t)
    (x : X) (hx : (shapeLabels T).count x = 1) (c : ℝ) :
    ∀ᵐ ω ∂physicalLaw D, ∀ σ : Configuration D.N,
      armProjection D p T t (exteriorOverlapTest D T x σ c) ω =
        ⟪Path.unitSpin D σ,Path.x D p ω⟫_ℝ-c := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  let f (z : Outcome (Configuration D.N) T) := readName T z x
  have hf : Measurable f := measurable_of_finite _
  have hM := physical_tree_name_kernel D hρ p T t hT x hx
  have hmm : ∀ᵐ ω : Sample D ∂physicalLaw D, ∀ σ : Configuration D.N,
      (∫ τ, QuantitativePaper.overlap D.N σ τ ∂Path.draw D p ω) =
        ⟪Path.unitSpin D σ,Path.x D p ω⟫_ℝ := draw_overlap_mean D hN hρ p
  filter_upwards [hmm] with ω hω σ
  have hObs (s : Configuration D.N) : Measurable (fun τ => QuantitativePaper.overlap D.N s τ-c) :=
    measurable_of_finite _
  change (∫ z, (fun τ => QuantitativePaper.overlap D.N σ τ-c) (f z)
    ∂trialTreeKernel D p T t (vectorTrialObservation D p ω.1)) = _
  rw [← integral_map hf.aemeasurable (hObs σ).aestronglyMeasurable,← Kernel.map_apply _ hf,hM]
  let _ : IsProbabilityMeasure (Path.draw D p (show Path.Point D from ω)) := inferInstance
  change (∫ τ, QuantitativePaper.overlap D.N σ τ-c ∂Path.draw D p ω) = _
  rw [integral_sub Integrable.of_finite (integrable_const _),integral_const,probReal_univ,one_smul,hω σ]

theorem native_arm_overlap_increment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (T : CompactShape X) (t : clocks T) (hT : clockOrdered p T t)
    (x : X) (hx : (shapeLabels T).count x = 1) (c : ℝ) :
    ∀ᵐ ω ∂physicalLaw D, ∀ σ : Configuration D.N,
      armProjection D p T t (exteriorOverlapTest D T x σ c) ω -
      armProjection D q T t (exteriorOverlapTest D T x σ c) ω =
        ⟪Path.x D p ω-Path.x D q ω,Path.unitSpin D σ⟫_ℝ := by
  have hQ : clockOrdered q T t := by
    cases T with
    | leaf => trivial
    | fork P => exact ⟨hqp.trans hT.1,hT.2⟩
  filter_upwards [native_arm_overlap_mean D hN hρ p T t hT x hx c,
    native_arm_overlap_mean D hN hρ q T t hQ x hx c] with ω hP hQ σ
  rw [hP σ,hQ σ,inner_sub_left,real_inner_comm (Path.x D p ω) _,real_inner_comm (Path.x D q ω) _]
  ring

end
end SKSharp.UpperFlank
