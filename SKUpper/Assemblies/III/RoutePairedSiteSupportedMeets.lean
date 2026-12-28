module
public import SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
public import SKUpper.Assemblies.III.RouteDistinctMixedRow
public import SKUpper.Route.ProtectedPartitionExhaustion
import all SKUpper.Assemblies.III.RouteDistinctMixedRow
import all SKUpper.Assemblies.III.MatchedReuseRankSumV6
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup
open scoped Classical

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open DistinctMixedRow (namedCreationRanks namedCreationRanks_map protected_drawnName_rank)
open private legal_of_nonzero from SKUpper.Assemblies.III.RouteDistinctMixedRow
open private addressRanks_ae from SKUpper.Assemblies.III.MatchedReuseRankSumV6
open private PairedSiteWithinMoveAEV6.mono from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6

private theorem supportedFreeRank_ae (D : Trial) :
    ∀ᵐ r ∂freeRanks D.s, freeQuantile D r ∈ freeSupport D := by
  have h : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D := Measure.support_mem_ae
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  rw [← hmap] at h
  exact ae_of_ae_map (parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable h

private theorem cdf_at_paid_address_ne (D : Trial) {k v : ℕ} (T : MarkedSkeleton v k)
    (a : AddressChoice v) (legal : legalChoice D T a)
    (paid : addressCoefficient D T a ≠ 0) :
    cdf D (choiceAddress D T a).2 ≠ 0 := by
  cases a with
  | inl i =>
    intro h
    exact paid (by simp [addressCoefficient,choiceAddress,legalChoice] at h ⊢; simp [h])
  | inr pair =>
    obtain ⟨i,w⟩ := pair
    have hw : w ∈ Ioo 0 (1 - D.s) := legal.1
    have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
    have h := parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hw
    change D.s + w ≤ cdf D (freeQuantile D w) at h
    change cdf D (freeQuantile D w) ≠ 0
    exact ne_of_gt (lt_of_lt_of_le (add_pos D.floorRange.1 hw.1) h)

private theorem withinMoveAE_paid_supported {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    PairedSiteWithinMoveAEV6 D H (fun u =>
      u.coefficient D H.skeleton ≠ 0 ∧ ∀ r ∈ u.creationRanks, freeQuantile D r ∈ freeSupport D) := by
  let T := H.skeleton
  let ω := addressRankMeasure D T
  let S := {r | freeQuantile D r ∈ freeSupport D}
  have hS : MeasurableSet S := (parisiFreeQuantile_measurable D.profile.val D.s)
    (Measure.isClosed_support (μ := freeMeasure D)).measurableSet
  have hpaid : ∀ᵐ a ∂ω, addressCoefficient D T a ≠ 0 := ae_addressCoefficient_ne_zero D T hk
  have hlegal : ∀ᵐ a ∂ω, legalChoice D T a := (addressRankMeasureLaw D H.vertices k T hk).2.1
  have hs := addressRanks_ae T hS (supportedFreeRank_ae D)
  have good := hpaid.and (hlegal.and hs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j ne
    simp [WithinMove.coefficient,WithinMove.creationRanks]
  · intro i
    filter_upwards [good] with a ha
    exact ⟨mul_ne_zero (by norm_num) ha.1, ha.2.2⟩
  · filter_upwards [good] with a ha
    filter_upwards [good] with b hb
    exact ⟨mul_ne_zero ha.1 hb.1,fun r hr =>
      (List.mem_append.1 hr).elim (ha.2.2 r) (hb.2.2 r)⟩
  · filter_upwards [good] with a ha
    exact ⟨mul_ne_zero (cdf_at_paid_address_ne D T a ha.2.1 ha.1) ha.1,ha.2.2⟩
  · filter_upwards [good] with a ha
    let Z := {w | (choiceAddress D T a).2 < freeQuantile D w}
    have hZ : MeasurableSet Z := (parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi
    have hw : ∀ᵐ r ∂freeRanks D.s, r ∈ Ioo 0 (1 - D.s) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae (s := Z) hw, ae_restrict_mem (μ := freeRanks D.s) hZ,
      ae_restrict_of_ae (s := Z) (supportedFreeRank_ae D)] with w hw hb hs
    have hpos : (choiceAddress D T a).2 < freeQuantile D w := hb
    refine ⟨?_,fun r hr => ?_⟩
    · change (if (w ∈ Ioo 0 (1 - D.s)) ∧ (choiceAddress D T a).2 < freeQuantile D w
          then addressCoefficient D T a else 0) ≠ 0
      rw [ite_eq_left (And.intro hw hpos)]
      exact ha.1
    · rcases List.mem_append.1 hr with h | h
      · exact ha.2.2 r h
      · rwa [List.mem_singleton.1 h]

private theorem protectedMeet_supported_of_paid {D : Trial} {p q : Level}
    (originals : orderedOriginals D p q) (A : protectedAppendsChoice D p q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (pu : u.coefficient D A.val.base.skeleton ≠ 0)
    (pv : v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0)
    (ru : ∀ r ∈ u.creationRanks, freeQuantile D r ∈ freeSupport D)
    (rv : ∀ r ∈ v.creationRanks, freeQuantile D r ∈ freeSupport D) :
    let X := A.val.summand u v
    ∀ (ab : Fin X.arity × Fin X.arity), ab.1 ≠ ab.2 → pairMeet X.history.original ab ∈ freeSupport D := by
  intro X ab ne
  have first := canonicalAppend_completeMarkedPairOrigins_of_nonzero A.val.first
    A.val.firstGeometry u pu (protectedSeed_complete A)
  have second := canonicalAppend_completeMarkedPairOrigins_of_nonzero (A.val.second u)
    (A.val.secondGeometry u) v pv first
  have notUnmarked := marked_testedOrigin_ne_unmarked X.history ab (second _ _ ne)
  have hu : legalMove D A.val.base.skeleton u := legal_of_nonzero _ _ pu
  have hv : legalMove D (u.apply A.val.first).after.skeleton v := legal_of_nonzero _ _ pv
  have levels := protectedAppend_originalMeetLevelsV6 A u v hu hv ab
  cases ho : X.history.testedOrigin ab with
  | unmarked => exact (notUnmarked ho).elim
  | earlier =>
    rw [levels.1 ho]
    exact originals.2.1.2
  | later =>
    rw [levels.2 ho]
    exact originals.1.2
  | drawn name r =>
    obtain ⟨created,hlevel⟩ := protected_drawnName_rank A u v hu hv ab ho
    have hr : r ∈ u.creationRanks ++ v.creationRanks := by
      rw [← namedCreationRanks_map A.val.base.nextMark u,
        ← namedCreationRanks_map (u.apply A.val.first).after.nextMark v, ← List.map_append]
      exact List.mem_map.mpr ⟨(name,r),created,rfl⟩
    rw [hlevel]
    exact (List.mem_append.1 hr).elim (ru r) (rv r)

theorem protectedSite_supportedMeets {D : Trial} {p q : Level}
    (originals : orderedOriginals D p q) (A : protectedAppendsChoice D p q) :
    PairedSiteWithinMoveAEV6 D A.val.base (fun u =>
      PairedSiteWithinMoveAEV6 D (u.apply A.val.first).after (fun v =>
        let X := A.val.summand u v
        (pairMeet X.history.original X.first = 0 ∨ pairMeet X.history.original X.first ∈ freeSupport D) ∧
        (pairMeet X.history.original X.second = 0 ∨ pairMeet X.history.original X.second ∈ freeSupport D))) := by
  refine (withinMoveAE_paid_supported A.val.base (by decide)).mono fun u hu => ?_
  refine (withinMoveAE_paid_supported (u.apply A.val.first).after (Fin.pos (u.apply A.val.first).first)).mono
    fun v hv => ?_
  let X := A.val.summand u v
  have h := protectedMeet_supported_of_paid originals A u v hu.1 hv.1 hu.2 hv.2
  have distinct := ConnectedAppends.pair_neV6 A.val u v
  exact ⟨Or.inr (h X.first (distinct 1)),Or.inr (h X.second (distinct 2))⟩

end SKUpper.Route
