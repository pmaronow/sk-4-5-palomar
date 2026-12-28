module
public import SKUpper.Route.Marked.CubicRestorationAxisState
public import SKUpper.Route.Marked.CubicRestorationProductBudget
import all SKUpper.Route.Marked.CubicRestorationAxisState
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private AxisFactorLists SplitAxisBound from SKUpper.Route.Marked.CubicRestorationAxisState
open private splitSourceJet_nil_boundedAxis from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem boundedAxis_congr_closed {Ω : Type*} {F G : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 1 F)
    (he : ∀ i ≤ 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, F i t z = G i t z) : ActiveBoundedAxisV3 1 G := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨C,hC,hbound⟩ := hF.1 i hi
    exact ⟨C,hC,fun t ht z => (he i hi t ht z) ▸ hbound t ht z⟩
  · intro i hi t ht z
    rw [← he (i+1) (by omega) t ht z]
    exact (hF.2.1 i hi t ht z).congr_of_mem (fun x hx => (he i hi.le x hx z).symm) ht
  · intro z
    exact (hF.2.2 z).congr (fun t ht => (he 1 le_rfl t ht z).symm)

private def axisComponent {D : Trial} (A : SourceChoices D) (moves : List (Fin 2))
    (i : ℕ) (t : ℝ) (xs : List (SplitRawTreeTest D)) : ℝ :=
  if i = 0 then splitSourceJet A t false moves xs else restoredSplitJet A t moves xs

private theorem splitAxis_nil (jets : CompensatedSourceRepeatedSourceJetStatement)
  (normal : RawNormalizationStatement)
  {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
  (A : SourceChoices D) (hA : RealizedSourceChoices D A) (L : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ActiveBoundedAxisV3 1 (fun i t (z : AxisFactorLists D L B) => axisComponent A [] i t z.val) := by
  obtain ⟨F,hF,he⟩ := splitSourceJet_nil_boundedAxis jets normal dom hA (n := 1) (L := L)
    (by decide) hB (fun z : AxisFactorLists D L B => z.val)
    (fun z => z.property.1) (fun z => z.property.2)
  apply boundedAxis_congr_closed hF
  intro i hi t ht z
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact he t z false
  · have hsource := (hF.2.1 0 (by decide) t ht z).congr_of_mem
      (fun r _ => (he r z false).symm) ht
    have htarget := splitValues_hasDerivWithinAt jets dom hA z.val (fun X hX => (z.property.2 X hX).1) ht
    have hu := uniqueDiffOn_Icc_zero_one t ht
    have h := (hsource.derivWithin hu).symm.trans (htarget.derivWithin hu)
    exact h

end SKUpper.Route.MarkedHeat.CubicRestoration
