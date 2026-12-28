module
public import EnergyForestPairReceipt
public import EnergyForestTrialMarginal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Energy
noncomputable section

variable {X : Type}

theorem detachedSide_receipts (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t q : Level} (htq : t ≤ q) (R : CompactForest X) (hR : R.forward t)
    (e x y : X) (hxy : x ≠ y)
    (he : (forestShapeLabels (forestShapeOf R).1).count e = 1)
    (hPair : ∀ v ∈ ({x,y} : Finset X), (forestShapeLabels (forestShapeOf R).1).count v = 1)
    (hTrim :
      R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = delayedPairForest x y q ∨
        (t = q ∧ R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = Spine.two x y))
    (w : ℝ) (j : ℕ) :
    let P := forestShapeOf R
    let K := trialPathForest D t P.1 P.2
    let E := forestReadName (Configuration D.N) P.1 e
    let H := fun v => |(overlap D.N (forestReadName (Configuration D.N) P.1 x v)
          (forestReadName (Configuration D.N) P.1 y v)-expectedSelfOverlap D q)/w|^j
    (∀ᵐ ω ∂Path.law D, (K ω).map E = Path.draw D t ω) ∧
      (∀ᵐ ω ∂Path.law D, (∫ v, (H v)^2 ∂K ω) =
        (Path.law D)[Path.sidePair D q w (2*j)|Path.past D t] ω) := by
  refine ⟨trialPathForest_readName_marginal D hρ t _ _ hR e he, ?_⟩
  rcases hTrim with hs|⟨rfl,hs⟩
  · exact trialNamedForest_pair_square D hN hρ htq R hR x y hxy w j hs hPair
  · exact trialNamedForest_pair_square_direct D hN hρ t R hR x y hxy w j hs hPair

end
end SKSharp.Energy
