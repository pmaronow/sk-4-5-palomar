module
public import SKUpper.Route.Marked.NativeClockContacts
public import SKUpper.Route.Marked.PhysicalRankedContacts
public import SKUpper.Route.Marked.WeightedRankRecords
public import SKUpper.Marked.RankedSchedule

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
open SKUpper.Marked SKUpper.Marked.IncidentSpatial SKUpper.Marked.FiveScore

namespace SKUpper.Route.MarkedHeat

set_option backward.isDefEq.respectTransparency false

def clockRankWeights (D E : Trial) {k : ℕ} (H : HistoryTree k) : RankedSourceTests H.vertices k :=
  let T := H.skeleton
  let τ (i : Fin k) : TreeAddress H.vertices := (T.terminal i,1)
  let w (a b : TreeAddress H.vertices) := extendedMean D (addressMeet T a b)
  rankedContactTable E T {
    oldPair := fun i l => w (τ i) (τ l)
    oldFresh := fun i a => w (τ i) a
    separate := w
    same := fun a => extendedMean D a.2
    future := fun _ r => extendedMean D r }

theorem clockRankWeights_bounded (D E : Trial) {k : ℕ} (H : HistoryTree k) :
    RankWeightsBounded (clockRankWeights D E H) := by
  let a := choiceAddress E H.skeleton
  let q := freeQuantile E
  have ha : Measurable a := measurable_choiceAddress E H.skeleton
  have hq : Measurable q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hm := measurable_addressMeetV4 H.skeleton
  have hMean := measurable_extendedMean D
  have bound (r : Level) : ‖extendedMean D r‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (extendedMean_mem_unit D r).1]
    exact (extendedMean_mem_unit D r).2
  refine ⟨fun i => ⟨?_, fun b => bound _⟩, ⟨?_, fun a b => bound _⟩,
    ⟨?_, fun a => bound _⟩, ⟨?_, fun a w => bound _⟩, ⟨measurable_const, fun w => by simp [clockRankWeights, rankedContactTable]⟩⟩
  · exact hMean.comp (hm.comp (measurable_const.prodMk ha))
  · exact hMean.comp (hm.comp (ha.prodMap ha))
  · exact hMean.comp ha.snd
  · exact hMean.comp (hq.comp measurable_snd)

theorem clockRankWeights_legal (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (j : ℕ)
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R) (P : SourceTest D k) (color : Fin 2)
    (A : AddressedSource (roundedTrialV5 D (sourceMesh H.original) j) H) (geometry : CanonicalAppendGeometry A) :
    let E := roundedTrialV5 D (sourceMesh H.original) j
    let μ := rawLaw R H.original.level H.original.tree
    LegalRankAgreementV5 E H.skeleton
      (rankMul (expectRankedV5 μ (fun z => scaleRankedV5 (readTreeTest D H.original P z.2)
        (recordFeatureSlots E R (sourceProbeFeature D color) H z))) (clockRankWeights D E H))
      (graftSlotsV5 A (clockGraftValue D R P color) (fun _ => 0)) := by
  let E := roundedTrialV5 D (sourceMesh H.original) j
  let μ := rawLaw R H.original.level H.original.tree
  let F := sourceProbeFeature D color
  let L := expectRankedV5 μ (fun z => scaleRankedV5 (readTreeTest D H.original P z.2)
    (recordFeatureSlots E R F H z))
  let W := clockRankWeights D E H
  let core (B : AddressedAppend H) := rowTestValue D R B.after.original (nativePairPayoffV4 D B P F)
  have h : LegalRankAgreementV5 E H.skeleton L (graftSlotsV5 A core (fun _ => 0)) :=
    recordFeatureSlots_legal E R hR H hk P F A geometry
  have pay (B : AddressedAppend H) (x : ℝ) (r : Level) (he : x = core B)
      (meet : nativeTestedMeet B (.inr false) (.inr true) = r) :
      x * extendedMean D r = clockGraftValue D R P color B := by
    rw [he, ← meet]
    rfl
  let a := choiceAddress E H.skeleton
  change LegalRankAgreementV5 E H.skeleton (rankMul L W) (graftSlotsV5 A (clockGraftValue D R P color) (fun _ => 0))
  constructor
  · intro i l ne
    have he := h.oldPair i l ne
    change L.oldPair i l = (if h : i ≠ l then core (A.oldPair i l h) else 0) at he
    rw [dite_eq_left ne] at he
    change L.oldPair i l * W.oldPair i l = if h : i ≠ l then clockGraftValue D R P color (A.oldPair i l h) else 0
    rw [dite_eq_left ne]
    exact pay (A.oldPair i l ne) _ _ he (oldPair_native_contacts E A geometry i l ne (.inr false) (.inr true))
  · intro i b hb
    exact pay (A.oldFresh i b) _ _ (h.oldFresh i b hb)
      (oldFresh_native_contacts E A geometry i b hb (.inr false) (.inr true))
  · intro b c hb hc
    exact pay (A.separate b c) _ _ (h.separate b c hb hc)
      (separate_native_contacts E A geometry b c hb hc (.inr false) (.inr true))
  · intro b hb
    have hm := same_native_contacts E A geometry b hb (.inr false) (.inr true)
    change nativeTestedMeet (A.same b) (.inr false) (.inr true) = addressMeet H.skeleton (a b) (a b) at hm
    have he : addressMeet H.skeleton (a b) (a b) = (a b).2 := by
      rw [addressMeet, ite_eq_left rfl, min_self]
    exact pay (A.same b) _ _ (h.same b hb) (hm.trans he)
  · intro b w hb hw ht
    exact pay (A.branch b w) _ _ (h.branch b w hb hw ht)
      (future_native_contacts E A geometry b w hb hw ht (.inr false) (.inr true))
  · intro w _
    change L.independent w * 0 = 0
    exact mul_zero _

end SKUpper.Route.MarkedHeat
