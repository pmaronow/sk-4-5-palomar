module
public import EnergyGlobal
public import PathBudget

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem collectInnovation_moment {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] (t : T → Level) (ht : Measurable t)
    (a b : Level) (hab : a ≤ b) {k : ℕ} {L B : ℝ} (hL : 0 ≤ L)
    (hd : χ.map (fun z => (t z:ℝ)) ≤ ENNReal.ofReal L • volume.restrict (Ioc (a:ℝ) (b:ℝ)))
    (he : MomentBound (Path.law D) k (fun ω => ∫ x in (a:ℝ)..(b:ℝ), Path.innovation D (realLevel x) ω) B) :
    MomentBound (Path.law D) k (Path.collect χ t (Path.innovation D)) (L*B) := by
  let Z : T × Path.Point D → Level × Path.Point D := Prod.map t id
  have hZ : Measurable Z := ht.prodMap measurable_id
  have h : Measurable ((Function.uncurry (Path.innovation D)) ∘ Z) := (Path.innovation_meas D).comp hZ
  have hM : Measurable (Path.collect χ t (Path.innovation D)) := h.stronglyMeasurable.integral_prod_left'.measurable
  let ν := volume.restrict (Ioc (a:ℝ) (b:ℝ))
  let τ := fun z => (t z:ℝ)
  have hτ : Measurable τ := measurable_subtype_coe.comp ht
  have hd' : χ.map τ ≤ ENNReal.ofReal L • ν := hd
  have hCollect (ω : Path.Point D) :
      0 ≤ Path.collect χ t (Path.innovation D) ω ∧
      Path.collect χ t (Path.innovation D) ω ≤ L*(∫ x in (a:ℝ)..(b:ℝ), Path.innovation D (realLevel x) ω) := by
    refine ⟨integral_nonneg fun z => Path.innovation_nonneg D (t z) ω,?_⟩
    let F := fun x : ℝ => Path.innovation D (realLevel x) ω
    let Y : ℝ → Level × Path.Point D := fun x => (realLevel x,ω)
    have hY : Measurable Y := continuous_projIcc.measurable.prodMk measurable_const
    have hF : Measurable ((Function.uncurry (Path.innovation D)) ∘ Y) := (Path.innovation_meas D).comp hY
    have hF' : Measurable F := hF
    have hi : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable 4 (.of_forall fun x => by
      change ‖Path.innovation D (realLevel x) ω‖ ≤ _
      rw [Real.norm_of_nonneg (Path.innovation_nonneg D _ _)]
      exact Path.innovation_le D _ _)
    have hI : Integrable F (ENNReal.ofReal L • ν) := hi.smul_measure ENNReal.ofReal_ne_top
    have hn : ∀ᵐ x ∂(ENNReal.ofReal L • ν), 0 ≤ F x := .of_forall fun _ => Path.innovation_nonneg D _ _
    have hle := integral_mono_measure hd' hn hI
    rw [integral_smul_measure,ENNReal.toReal_ofReal hL,smul_eq_mul,integral_map hτ.aemeasurable hF'.aestronglyMeasurable] at hle
    simp only [F,τ,realLevel_endpoint] at hle
    rw [intervalIntegral.integral_of_le (show (a:ℝ)≤b from hab)]
    exact hle
  have hs := he.scale L
  rw [abs_of_nonneg hL] at hs
  refine hs.mono hM.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [abs_of_nonneg (hCollect ω).1]
  exact (hCollect ω).2.trans (le_abs_self _)

end
end SKSharp.Energy
