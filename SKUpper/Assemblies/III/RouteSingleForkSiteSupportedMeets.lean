module
public import SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
import all SKUpper.Assemblies.III.RouteSingleForkRankVariation
import all SKUpper.Assemblies.III.RouteDistinctMixedRow
import all SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open private withinMoveAE_paid_supported from SKUpper.Assemblies.III.RoutePairedSiteSupportedMeets
open private drawnOrigin_creation from SKUpper.Assemblies.III.RouteSingleForkRankVariation
open private legal_of_nonzero from SKUpper.Assemblies.III.RouteDistinctMixedRow
open private prescribedMarkLevels prescribedMarkLevels_of_move originalMeetOfOrigin
  from SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
open private PairedSiteWithinMoveAEV6.mono from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6

private theorem singleSeed_complete {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    CompleteMarkedPairOrigins A.val.base := by
  let H := A.val.base
  obtain ⟨_,hG⟩ := A.property.1
  obtain ⟨m,hm,_,_,point⟩ := A.property.2.1
  intro i j ne
  let path := commonFieldPath H.original.tree (H.original.labels i) (H.original.labels j)
  have hpath : path = [.advance] := by
    dsimp only [path]
    rw [hG]
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne rfl).elim
  exact ⟨m,hm,by change m.vertex = (H.contraction.point path).1; rw [hpath,point]⟩

private theorem singleSeed_markLevels {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    prescribedMarkLevels A.val.base p p := by
  let H := A.val.base
  obtain ⟨_,hG⟩ := A.property.1
  obtain ⟨m₀,hm₀,name₀,_,point⟩ := A.property.2.1
  have depth : fieldNodeDepth H.original.tree [.advance] = some 1 := by rw [hG]; rfl
  have level := (H.contraction.location _ _ depth).2
  change H.contraction.point [.advance] = _ at point
  rw [point,hG] at level
  intro m hm _
  have hmBelow := H.marksBelow m hm
  change m.name < A.val.base.nextMark at hmBelow
  rw [A.property.2.2] at hmBelow
  have hn : m.name = 0 := by omega
  have he := H.marksNamed m hm m₀ hm₀ (hn.trans name₀.symm)
  rw [he]
  exact ⟨fun _ => level,fun _ => level⟩

private theorem singleForkPaidMeet_supported {D : Trial} {p : Level} (hp : prescribedOriginal D p)
    (A : singleForkAppendsChoice D p) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (pu : u.coefficient D A.val.base.skeleton ≠ 0)
    (pv : v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0)
    (ru : ∀ r ∈ u.creationRanks, freeQuantile D r ∈ freeSupport D)
    (rv : ∀ r ∈ v.creationRanks, freeQuantile D r ∈ freeSupport D) :
    let X := A.val.summand u v
    ∀ (ab : Fin X.arity × Fin X.arity), ab.1 ≠ ab.2 → pairMeet X.history.original ab ∈ freeSupport D := by
  intro X ab ne
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have hu := legal_of_nonzero A.val.base.skeleton u pu
  have hv := legal_of_nonzero U.after.skeleton v pv
  have hU := canonicalAppend_completeMarkedPairOrigins_of_nonzero A.val.first A.val.firstGeometry
    u pu (singleSeed_complete A)
  have hV := canonicalAppend_completeMarkedPairOrigins_of_nonzero (A.val.second u) (A.val.secondGeometry u)
    v pv hU
  have unmarked := marked_testedOrigin_ne_unmarked X.history ab (hV _ _ ne)
  have hUlevel := prescribedMarkLevels_of_move A.val.firstGeometry (singleSeed_markLevels A) u hu
  have hVlevel := prescribedMarkLevels_of_move (A.val.secondGeometry u) hUlevel v hv
  have levels := originalMeetOfOrigin hVlevel ab
  cases ho : X.history.testedOrigin ab with
  | unmarked => exact (unmarked ho).elim
  | earlier =>
    have eq : pairMeet X.history.original ab = p := levels.1 ho
    exact eq.symm ▸ hp.2
  | later =>
    have eq : pairMeet X.history.original ab = p := levels.2 ho
    exact eq.symm ▸ hp.2
  | drawn name r =>
    obtain ⟨hr,eq⟩ := drawnOrigin_creation A.val (singleForkBase_marks_unpaid A) u v hu hv ab ho
    have hr' : r ∈ u.creationRanks ++ v.creationRanks := by
      rw [← singleForkAppendCreationRoster_ranks A.val u v]
      exact List.mem_map.mpr ⟨(name,r),hr,rfl⟩
    rw [eq]
    exact (List.mem_append.1 hr').elim (ru r) (rv r)

theorem singleForkSite_supportedMeets {D : Trial} {p : Level} (hp : prescribedOriginal D p)
    (A : singleForkAppendsChoice D p) :
    PairedSiteWithinMoveAEV6 D A.val.base (fun u =>
      PairedSiteWithinMoveAEV6 D (u.apply A.val.first).after (fun v =>
        let X := A.val.summand u v
        pairMeet X.history.original X.first ∈ freeSupport D ∧
          pairMeet X.history.original X.second ∈ freeSupport D)) := by
  refine (withinMoveAE_paid_supported A.val.base (by decide)).mono fun u hu => ?_
  let U := u.apply A.val.first
  refine (withinMoveAE_paid_supported U.after (Fin.pos U.first)).mono fun v hv => ?_
  let X := A.val.summand u v
  let V := v.apply (A.val.second u)
  have h := singleForkPaidMeet_supported hp A u v hu.1 hv.1 hu.2 hv.2
  exact ⟨h X.first (fun eq => U.distinct (V.keep.spin_injective eq)),h X.second V.distinct⟩

end SKUpper.Route
