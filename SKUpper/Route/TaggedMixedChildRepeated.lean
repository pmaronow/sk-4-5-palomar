module
public import SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SKUpper.Route
open Marked
open private varianceMap_order responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedDisconnectedV3
open private measurable_endpointKernel from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3

theorem taggedScalarPairFrom_advance (R : CascadeRow 1) (hR : AdmissibleRow R)
    (g : Couplings 1) (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin 1 → ℝ) :
    taggedScalarPairFrom R g a c x =
      ∫ y, taggedScalarPairFrom R g b c y ∂edgeEndpoint R g a b x := by
  let μ := edgeEndpoint R g a b x
  let K : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) :=
    ⟨edgeEndpoint R g b c, measurable_endpointKernel normalizedRowLawsV3.1 R hR g b c hbc⟩
  let _ : IsProbabilityMeasure μ :=
    ((normalizedRowLawsV3.2.2 _ R hR).2 g a b x hab).1
  let _ : IsMarkovKernel K := ⟨fun y =>
    ((normalizedRowLawsV3.2.2 _ R hR).2 g b c y hbc).1⟩
  let f := fun z => taggedScalarTerminalMean R g c z ^ 2
  have hf : Measurable f :=
    ((scalarTerminalMean_measurable R hR g).comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hF (z : Fin 1 → ℝ) : |f z| ≤ 1 := by
    dsimp only [f]
    rw [abs_pow, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (scalarTerminalMean_bound R hR g c z) 2
  have hLaw : K ∘ₘ μ = edgeEndpoint R g a c x :=
    (rowSemigroupV3 1 R hR g a b c x hab hbc).2
  change (∫ z, f z ∂edgeEndpoint R g a c x) = ∫ y, ∫ z, f z ∂K y ∂μ
  rw [← hLaw, tagged_integral_bind_unit μ K hf hF]

theorem taggedCrossedFourSpin_reuseLeft (D : Trial) (hρ : 0 < D.ρ) {k : ℕ}
    (G : OriginalTree k) (i j l : Fin k) (hjl : j ≠ l) (s : Level)
    (hMeet : s ≤ pairMeet G (j,l)) :
    taggedScalarSpinMoment D G (fun σ =>
      (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) *
      (Paper.spinSign (σ i 0) * Paper.spinSign (σ l 0))) =
      let R := responseScalarRow D
      let a := varianceMap D s
      let p := varianceMap D (pairMeet G (j,l))
      ∫ g, ∫ x, taggedScalarPairFrom R g a p x
        ∂edgeEndpoint R g 0 a 0 ∂rowRoot R := by
  have hCancel :
      (fun σ : Fin k → Configuration 1 =>
        (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) *
        (Paper.spinSign (σ i 0) * Paper.spinSign (σ l 0))) =
        (fun σ => Paper.spinSign (σ j 0) * Paper.spinSign (σ l 0)) := by
    funext σ
    calc
      _ = (Paper.spinSign (σ i 0)) ^ 2 *
        (Paper.spinSign (σ j 0) * Paper.spinSign (σ l 0)) := by ring
      _ = _ := by rw [Paper.spinSign_sq, one_mul]
  rw [hCancel, taggedScalarPair_trueMeet D hρ G j l hjl]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g =>
    taggedScalarPairFrom_advance (responseScalarRow D) (responseScalarRow_admissible D hρ)
      g 0 (varianceMap D s) (varianceMap D (pairMeet G (j,l))) (varianceMap D s).property.1
      ((varianceMap_order D hρ).1.monotone hMeet) 0

theorem taggedCrossedFourSpin_reuseBoth (D : Trial) (hρ : 0 < D.ρ) {k : ℕ}
    (G : OriginalTree k) (i j : Fin k) :
    taggedScalarSpinMoment D G (fun σ =>
      (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) *
      (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0))) = 1 := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let q := varianceMap D ∘ G.level
  obtain ⟨hm,h0,h1⟩ := varianceMap_order D hρ
  have hTop : q 0 = 1 := by simp [q, G.schedule.2.1, h1]
  have hBot : q G.depth = 0 := by simp [q, G.schedule.2.2, h0]
  let _ : IsProbabilityMeasure (rawLaw R q G.tree) :=
    (normalizedRowLawsV3.1 1 R hR).2.2.2.2.2.2.2 G.depth q G.tree hTop
      (hm.monotone.comp_antitone G.schedule.1) hBot
  have hCancel (σ : Fin k → Configuration 1) :
      (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) *
      (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) = 1 := by
    calc
      _ = (Paper.spinSign (σ i 0)) ^ 2 * (Paper.spinSign (σ j 0)) ^ 2 := by ring
      _ = 1 := by simp
  rw [funext hCancel]
  unfold taggedScalarSpinMoment
  change (∫ _z : RawSample 1 G.tree, (1 : ℝ) ∂rawLaw R q G.tree) = 1
  simp

end SKUpper.Route
