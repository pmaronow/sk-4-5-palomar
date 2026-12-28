module
public import SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private RankedSlot RankedSourceTests.read ActiveBoundedAxisV3.getD
  ActiveBoundedAxisV3.rankedSourceEvaluation from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3

private def rankToChoice {v k : ℕ} : RankedSlot v k → Option (WithinMove v k ⊕ ℝ)
  | .oldPair i j => if h : i ≠ j then some (.inl (.oldPair i j h)) else none
  | .oldFresh i w => some (.inl (.oldFresh i w))
  | .separate v w => some (.inl (.separate v w))
  | .same w => some (.inl (.same w))
  | .branch v w => some (.inl (.branch v w))
  | .independent w => some (.inr w)

def restoredRankRows {v k : ℕ} (f : WithinMove v k ⊕ ℝ → ℝ) : RankedSourceTests v k where
  oldPair := fun i j => if ne : i ≠ j then f (.inl (.oldPair i j ne)) else 0
  oldFresh := fun i a => f (.inl (.oldFresh i a))
  separate := fun a b => f (.inl (.separate a b))
  same := fun a => f (.inl (.same a))
  branch := fun a w => f (.inl (.branch a w))
  independent := fun w => f (.inr w)

theorem restoredRankStep_boundedAxis {Θ : Type*} {D : Trial} {L : ℕ}
    {v k : Θ → ℕ} (T : (z : Θ) → MarkedSkeleton (v z) (k z))
    (hk : ∀ z, 0 < k z) (hL : ∀ z, k z ≤ L)
    (f : ℕ → ℝ → (z : Θ) → (WithinMove (v z) (k z) ⊕ ℝ) → ℝ)
    (hF : ActiveBoundedAxisV3 1 (fun i t (w : (z : Θ) × (WithinMove (v z) (k z) ⊕ ℝ)) => f i t w.1 w.2))
    (hMeas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, RankedSourceIntegrable D (T z) (restoredRankRows (f 0 t z))) :
    ActiveBoundedAxisV3 1 (fun i t z => rankedSourceEvaluation D (T z) (restoredRankRows (f i t z))) := by
  apply ActiveBoundedAxisV3.rankedSourceEvaluation T hk hL _ hMeas
  let reindex (w : (z : Θ) × RankedSlot (v z) (k z)) : Option ((z : Θ) × (WithinMove (v z) (k z) ⊕ ℝ)) :=
    (rankToChoice w.2).map (fun x => ⟨w.1,x⟩)
  have hRead (i : ℕ) (t : ℝ) (w : (z : Θ) × RankedSlot (v z) (k z)) :
      (restoredRankRows (f i t w.1)).read w.2 = ((reindex w).map (fun x => f i t x.1 x.2)).getD 0 := by
    rcases w with ⟨z, s⟩
    cases s with
    | oldPair i j => by_cases h : i = j <;> simp [restoredRankRows, RankedSourceTests.read, reindex, rankToChoice, h]
    | oldFresh | separate | same | branch | independent => rfl
  simpa only [hRead] using hF.getD reindex

theorem splitEvaluationFor_hasDerivWithinAt {D : Trial} (X : SplitRawTreeTest D)
    (A : AddressedSource D X.history) (c : Fin 2) (hk : 0 < X.arity)
    (F : ℕ → ℝ → List (SplitRawTreeTest D) → ℝ)
    (hF : ActiveBoundedAxisV3 1 (fun i t (u : WithinMove X.history.vertices X.arity ⊕ ℝ) =>
      F i t (match u with
        | .inl m => [X.insert (m.apply A) c false]
        | .inr w => [X, splitIndependentRawTest D (A.independent w) c false])))
    (hMeas : ∀ r ∈ Icc (0 : ℝ) 1,
      RankedSourceIntegrable D X.history.skeleton (activeSplitTestsV3 X A c false (F 0 r)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => splitEvaluationFor X A c false (F 0 r))
      (splitEvaluationFor X A c false (F 1 t)) (Icc 0 1) t := by
  let f (i : ℕ) (r : ℝ) (_ : Unit) (u : WithinMove X.history.vertices X.arity ⊕ ℝ) :=
    F i r (match u with
      | .inl m => [X.insert (m.apply A) c false]
      | .inr w => [X, splitIndependentRawTest D (A.independent w) c false])
  have hf : ActiveBoundedAxisV3 1 (fun i r (u : (_ : Unit) × (WithinMove X.history.vertices X.arity ⊕ ℝ)) =>
      f i r u.fst u.snd) :=
    ⟨fun i hi => by
        obtain ⟨C, hC, h⟩ := hF.1 i hi
        exact ⟨C, hC, fun r hr u => h r hr u.snd⟩,
      fun i hi r hr u => hF.2.1 i hi r hr u.snd,
      fun u => hF.2.2 u.snd⟩
  have hAxis := restoredRankStep_boundedAxis (D := D) (L := X.arity)
    (fun _ : Unit => X.history.skeleton) (fun _ => hk) (fun _ => le_rfl) f hf
    (fun r hr _ => hMeas r hr)
  exact hAxis.2.1 0 (by decide) t ht ()

end SKUpper.Route.MarkedHeat.CubicRestoration
