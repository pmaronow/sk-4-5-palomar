module
public import EnergyDetachedCorrection

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Path
open scoped Classical InnerProductSpace MatrixOrder
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem detachedSide_average (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t q : Level} (htq : t ≤ q) (R : CompactForest X) (hR : R.forward t)
    (x y : X) (hxy : x ≠ y)
    (hPair : ∀ v ∈ ({x,y} : Finset X), (forestShapeLabels (forestShapeOf R).1).count v = 1)
    (hTrim : R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = delayedPairForest x y q ∨
      (t = q ∧ R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = Spine.two x y))
    (F : PairSpin D → ℝ) :
    let P := forestShapeOf R
    let K := trialPathForest D t P.1 P.2
    let H := fun v => F (forestReadName (Configuration D.N) P.1 x v,
      forestReadName (Configuration D.N) P.1 y v)
    (fun ω => ∫ v, H v ∂K ω) =ᵐ[Path.law D] (Path.law D)[pathPairRead D q F|Path.past D t] := by
  change trialNamedForestRead D t R {x,y} (namedPairTest D x y F) =ᵐ[Path.law D] _
  rcases hTrim with hTrim|⟨rfl,hTrim⟩
  · have hMR (z : X) (hz : z ∈ ({x,y} : Finset X)) :
        (forestShapeLabels (forestShapeOf (delayedPairForest x y q)).1).count z = 1 := by
      rcases Finset.mem_insert.mp hz with rfl|h
      · simp [delayedPairForest,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy]
      · obtain rfl := Finset.mem_singleton.mp h
        simp [delayedPairForest,Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy.symm]
    exact (trialNamedForest_trim D hρ t R _ hR {x,y} (namedPairTest D x y F) hTrim hPair hMR).trans
      (trialNamedForest_pair_projection D hN hρ htq x y hxy F)
  · have hMR (z : X) (hz : z ∈ ({x,y} : Finset X)) :
        (forestShapeLabels (forestShapeOf (Spine.two x y)).1).count z = 1 := by
      rcases Finset.mem_insert.mp hz with rfl|h
      · simp [Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy]
      · obtain rfl := Finset.mem_singleton.mp h
        simp [Spine.two,CompactTree.twig,forestShapeOf,shapeOf,shapeLabels,forestShapeLabels,hxy.symm]
    exact (trialNamedForest_trim D hρ t R _ hR {x,y} (namedPairTest D x y F) hTrim hPair hMR).trans
      (trialNamedForest_pair_projection_direct D hN hρ t x y hxy F)

theorem detachedNamedCorrection_sidePair (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t q p : Level} (htq : t ≤ q) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (R : CompactForest X) (hR : R.forward t)
    (e x y : X) (hxy : x ≠ y) (he : (forestShapeLabels (forestShapeOf R).1).count e = 1)
    (hPair : ∀ v ∈ ({x,y} : Finset X), (forestShapeLabels (forestShapeOf R).1).count v = 1)
    (hTrim : R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = delayedPairForest x y q ∨
      (t = q ∧ R.trimKeep (fun v => v ∈ ({x,y} : Finset X)) = Spine.two x y))
    (w : ℝ) (j : ℕ) (g : ℝ) :
    let P := forestShapeOf R
    let K := trialPathForest D t P.1 P.2
    let E := forestReadName (Configuration D.N) P.1 e
    let H := fun v => |(overlap D.N (forestReadName (Configuration D.N) P.1 x v)
      (forestReadName (Configuration D.N) P.1 y v)-expectedSelfOverlap D q)/w|^j
    detachedNamedCorrection D p U K E H g =ᵐ[Path.law D] fun ω =>
      (Path.law D)[Path.sidePair D q w j|Path.past D t] ω *
        ⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (Path.x D t ω)⟫_ℝ := by
  let P := forestShapeOf R
  let K := trialPathForest D t P.1 P.2
  let E := forestReadName (Configuration D.N) P.1 e
  let F : PairSpin D → ℝ := fun z => |(overlap D.N z.1 z.2-expectedSelfOverlap D q)/w|^j
  let H := fun v => F (forestReadName (Configuration D.N) P.1 x v,
    forestReadName (Configuration D.N) P.1 y v)
  let _ := forestOutcomeSingleton (S:=Configuration D.N) P.1
  let _ := trialPathForest_markov D t P.1 P.2
  have hQ := trialPathForest_readName_marginal D hρ t _ _ hR e he
  have hh := detachedSide_average D hN hρ htq R hR x y hxy hPair hTrim F
  change (fun ω => ∫ v, H v ∂K ω) =ᵐ[Path.law D] _ at hh
  have hF : pathPairRead D q F = Path.sidePair D q w j := funext (pathPairRead_power D q w j)
  rw [hF] at hh
  change detachedNamedCorrection D p U K E H g =ᵐ[Path.law D] _
  refine (detachedNamedCorrection_eq D hN hρ t p U hU K E H hQ g).trans ?_
  filter_upwards [hh] with ω hω
  exact congrArg (fun r => r*⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (Path.x D t ω)⟫_ℝ) hω

end
end SKSharp.Energy
