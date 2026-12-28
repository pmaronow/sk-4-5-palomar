module
public import SKUpper.Route.TaggedMixedChildSections
import all SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import SKUpper.Marked.Continuation
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

namespace SKUpper.Route
open Marked
open private scalarSign measurable_scalarSign from SKUpper.Route.TaggedFourSpin
open private responseScalarRow_admissible varianceMap_order from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private rowTailSpins bind_map_measurable from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3

theorem taggedScalarTerminalMean_measurable_all (R : CascadeRow 1) (hR : AdmissibleRow R) :
    Measurable (fun z : Couplings 1 × Level × (Fin 1 → ℝ) =>
      taggedScalarTerminalMean R z.1 z.2.1 z.2.2) := by
  let Z := Couplings 1 × Level × (Fin 1 → ℝ)
  let E : Kernel Z (Fin 1 → ℝ) :=
    ⟨fun z => edgeEndpoint R z.1 z.2.1 1 z.2.2,
      (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk
          (measurable_const.prodMk measurable_snd.snd)))⟩
  let _ : IsMarkovKernel E := ⟨fun z =>
    ((normalizedRowLawsV3.2.2 1 R hR).2 z.1 z.2.1 1 z.2.2 z.2.1.property.2).1⟩
  let f : Z × (Fin 1 → ℝ) → RowEntrance 1 := fun z => (z.1.1,z.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  let G := (Kernel.id ×ₖ E).map f
  let B : Kernel (RowEntrance 1) (Configuration 1) :=
    ⟨fun z => rowGibbs R z.1 z.2, (normalizedRowLawsV3.1 1 R hR).2.1⟩
  let _ : IsMarkovKernel B := ⟨fun z => (normalizedRowLawsV3.1 1 R hR).2.2.1 z.1 z.2⟩
  let K := B ∘ₖ G
  have hG (z : Z) : G z = (E z).map (Prod.mk z.1) := by
    have pair : (Kernel.id ×ₖ E) z = (E z).map (Prod.mk z) := by
      ext s hs
      rw [Kernel.id_prod_apply' _ _ hs,Measure.map_apply measurable_prodMk_left hs]
    rw [Kernel.map_apply _ hf,pair,Measure.map_map hf measurable_prodMk_left]
    rfl
  have hK (z : Z) : K z = rowTailSpins R z.1 z.2.1 z.2.2 := by
    rw [show K = B ∘ₖ G from rfl,Kernel.comp_apply,hG]
    change ((E z).map (Prod.mk z.1)).bind (fun y => rowGibbs R y.1 y.2) =
      (E z).bind (rowGibbs R z.1)
    exact bind_map_measurable _ measurable_prodMk_left (normalizedRowLawsV3.1 1 R hR).2.1
  have h := measurable_scalarSign.stronglyMeasurable.integral_kernel (κ := K)
  unfold taggedScalarTerminalMean
  simpa only [hK] using h.measurable

theorem taggedMixedChildMeetValue_measurable_all {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Measurable (fun z : Couplings 1 × (Fin 1 → ℝ) × Level =>
      taggedMixedChildMeetValue D z.1 s z.2.1 z.2.2) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let a := varianceMap D s
  let t := fun q : Level => max a (varianceMap D q)
  have ht : Measurable t := measurable_const.max ((varianceMap_order D hρ).1.monotone.measurable)
  let Z := Couplings 1 × (Fin 1 → ℝ) × Level
  let K : Kernel Z (Fin 1 → ℝ) :=
    ⟨fun z => edgeEndpoint R z.1 a (t z.2.2) z.2.1,
      (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
        (measurable_fst.prodMk (measurable_const.prodMk
          ((ht.comp measurable_snd.snd).prodMk measurable_snd.fst)))⟩
  let _ : IsMarkovKernel K := ⟨fun z =>
    ((normalizedRowLawsV3.2.2 1 R hR).2 z.1 a (t z.2.2) z.2.1 (le_max_left _ _)).1⟩
  have hf : Measurable (Function.uncurry
      (fun (z : Z) y => taggedScalarTerminalMean R z.1 (t z.2.2) y ^ 2)) :=
    ((taggedScalarTerminalMean_measurable_all R hR).comp
      (measurable_fst.fst.prodMk ((ht.comp measurable_fst.snd.snd).prodMk measurable_snd))).pow_const 2
  exact (hf.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable

end SKUpper.Route
