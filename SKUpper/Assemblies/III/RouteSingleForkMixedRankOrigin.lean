module
public import SKUpper.Assemblies.III.RouteSingleForkSiteSupportedMeets
public import SKUpper.Statements.III.SingleForkMixedPartsV4
import all SKUpper.Assemblies.III.RouteSingleForkSiteSupportedMeets
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.RouteDistinctMixedRow
import all SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open private singleSeed_complete singleSeed_markLevels from SKUpper.Assemblies.III.RouteSingleForkSiteSupportedMeets
open private drawnOrigin_creation from SKUpper.Assemblies.III.RouteSingleForkRankVariation
open private legal_of_nonzero from SKUpper.Assemblies.III.RouteDistinctMixedRow
open private prescribedMarkLevels_of_move originalMeetOfOrigin
  from SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6

theorem singleForkPaidOrigin {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (pu : u.coefficient D A.val.base.skeleton ≠ 0)
    (pv : v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0) :
    let X := A.val.summand u v
    ∀ (ab : Fin X.arity × Fin X.arity), ab.1 ≠ ab.2 →
      atOriginalTag X.history ab p ∨
      ∃ (name : ℕ) (w : ℝ), X.history.testedOrigin ab = .drawn name w ∧
        w ∈ u.creationRanks ++ v.creationRanks ∧ pairMeet X.history.original ab = freeQuantile D w := by
  intro X ab ne
  let U := u.apply A.val.first
  have hu := legal_of_nonzero A.val.base.skeleton u pu
  have hv := legal_of_nonzero U.after.skeleton v pv
  have first := canonicalAppend_completeMarkedPairOrigins_of_nonzero A.val.first A.val.firstGeometry
    u pu (singleSeed_complete A)
  have second := canonicalAppend_completeMarkedPairOrigins_of_nonzero (A.val.second u)
    (A.val.secondGeometry u) v pv first
  have unmarked := marked_testedOrigin_ne_unmarked X.history ab (second _ _ ne)
  have hm := prescribedMarkLevels_of_move A.val.firstGeometry (singleSeed_markLevels A) u hu
  have hn := prescribedMarkLevels_of_move (A.val.secondGeometry u) hm v hv
  have levels := originalMeetOfOrigin hn ab
  cases ho : X.history.testedOrigin ab with
  | unmarked => exact (unmarked ho).elim
  | earlier => exact Or.inl ⟨levels.1 ho, Or.inl ho⟩
  | later => exact Or.inl ⟨levels.2 ho, Or.inr ho⟩
  | drawn name w =>
    obtain ⟨hr,eq⟩ := drawnOrigin_creation A.val (singleForkBase_marks_unpaid A) u v hu hv ab ho
    refine Or.inr ⟨name,w,rfl,?_,eq⟩
    rw [← singleForkAppendCreationRoster_ranks A.val u v]
    exact List.mem_map.mpr ⟨(name,w),hr,rfl⟩

theorem singleForkMixedPaidOrigin {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (pu : u.coefficient D A.val.base.skeleton ≠ 0)
    (pv : v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0) :
    let X := A.val.summand u v
    ¬ (singleForkDrawnV4 X = true ∨ singleForkTaggedV4 p X) →
      ∃ w ∈ u.creationRanks ++ v.creationRanks,
        (pairMeet X.history.original X.first = p ∧
          pairMeet X.history.original X.second = freeQuantile D w) ∨
        (pairMeet X.history.original X.second = p ∧
          pairMeet X.history.original X.first = freeQuantile D w) := by
  intro X mixed
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have h₁ : X.first.1 ≠ X.first.2 := fun eq => U.distinct (V.keep.spin_injective eq)
  have h₂ : X.second.1 ≠ X.second.2 := V.distinct
  have a := singleForkPaidOrigin A u v pu pv X.first h₁
  have b := singleForkPaidOrigin A u v pu pv X.second h₂
  rcases a with h | ⟨name₁,w₁,o₁,r₁,m₁⟩
  · rcases b with h' | ⟨_,w,_,r,m⟩
    · exact (mixed (Or.inr ⟨h,h'⟩)).elim
    · exact ⟨w,r,Or.inl ⟨h.1,m⟩⟩
  · rcases b with h | ⟨name₂,w₂,o₂,_,_⟩
    · exact ⟨w₁,r₁,Or.inr ⟨h.1,m₁⟩⟩
    · apply (mixed (Or.inl ?_)).elim
      change (isDrawn ((A.val.summand u v).history.testedOrigin X.first) &&
        isDrawn ((A.val.summand u v).history.testedOrigin X.second)) = true
      rw [o₁,o₂]
      rfl

end SKUpper.Route
