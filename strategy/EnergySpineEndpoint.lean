module
public import EnergySpineTrial
public import SpineEndpoint

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}

theorem forestClockOrdered_shape_append (q : ClockLevel) (L R : CompactForest X) :
    forestClockOrdered q (forestShapeOf (L.append R)).1 (forestShapeOf (L.append R)).2 ↔
      forestClockOrdered q (forestShapeOf L).1 (forestShapeOf L).2 ∧
        forestClockOrdered q (forestShapeOf R).1 (forestShapeOf R).2 := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, forestShapeOf, forestClockOrdered]
  | cons T L _ ih =>
    simp only [CompactForest.append, forestShapeOf, forestClockOrdered]
    rw [ih]
    exact and_assoc.symm

theorem clockOrdered_plug (S : Spine X) (a : ClockLevel) (T : CompactTree X) :
    clockOrdered a (shapeOf (S.plug T)).1 (shapeOf (S.plug T)).2 ↔
      S.ordered a ∧ S.sideOrdered ∧ clockOrdered (S.cut a) (shapeOf T).1 (shapeOf T).2 := by
  induction S generalizing a with
  | hole => simp [plug, ordered, sideOrdered, cut]
  | fork q l s r hs =>
    change (a ≤ q ∧
      forestClockOrdered q (forestShapeOf (l.append (.cons (s.plug T) r))).1
        (forestShapeOf (l.append (.cons (s.plug T) r))).2) ↔ _
    rw [forestClockOrdered_shape_append]
    simp only [forestShapeOf, forestClockOrdered, hs, ordered, sideOrdered, cut]
    tauto

theorem trialFork_endpoint (D : Trial) (hρ : 0 < D.ρ) (S : Spine X)
    (p : Level) (P : CompactForest X) (F : CompactTree X → (X → Configuration D.N) → ℝ)
    (hClock : clockOrdered 0 (shapeOf (S.plug (.fork p P))).1 (shapeOf (S.plug (.fork p P))).2)
    (hNodup : (S.plug (.fork p P)).labels.Nodup) :
    endpointValue (trialCompleted D hρ) D.profile.val D.s id
      (fun u q z => F (CompactShape.realize u q) (readName u z)) (S.plug (.fork p P)) =
      ∫ y, F (S.plug (.fork p P)) (readName (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P y))
        ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p P) := by
  let T := S.plug (.fork p P)
  let U := shapeOf T
  let M : Finset X := ⟨T.labels,hNodup⟩
  have hcount (x : X) (h : x ∈ M) : T.labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hNodup h
  have hMU : shapeLabels U.1 = M.val := by
    rw [← labels_realize _ U.2, realize_shapeOf]
  have hU : CompactShape.realize U.1 U.2 = T := realize_shapeOf T
  have hMV : shapeLabels (S.continuationShape (.fork p P)) = M.val :=
    S.continuationShape_labels (.fork p P)
  have ht := (S.clockOrdered_plug 0 (.fork p P)).mp hClock
  have hp : S.cut 0 ≤ p := ht.2.2.1
  have hP : forestClockOrdered p (forestShapeOf P).1 (forestShapeOf P).2 := ht.2.2.2
  have h := S.trialFork_named_integral D hρ ht.1 ht.2.1 hp P hP M
    (fun a => F T (Rearranged.extend a)) hcount
  change endpointValue (trialCompleted D hρ) D.profile.val D.s id
    (fun u q z => F (CompactShape.realize u q) (readName u z)) T = _
  rw [show (endpointValue (trialCompleted D hρ) D.profile.val D.s id
    (fun u q z => F (CompactShape.realize u q) (readName u z)) T) =
      ∫ z, F T (readName U.1 z) ∂spinLaw (trialCompleted D hρ) D.profile.val D.s U.1 U.2 from by
    simpa only [hU, mapClocks_id] using
      endpointValue_ordered (trialCompleted D hρ) D.profile.val D.s id
        (fun u q z => F (CompactShape.realize u q) (readName u z)) U.1 U.2 hClock]
  change (∫ z, F T (Rearranged.extend (readNames M U.1 z))
      ∂spinLaw (trialCompleted D hρ) D.profile.val D.s U.1 U.2) = _ at h
  simpa only [Rearranged.complete_read hMU, Rearranged.complete_read hMV] using h

end
end SKSharp.Heat.Spine
