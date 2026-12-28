module
public import SKUpper.MarkedAdapters.NativeCanonicalOldFreshV4
public import SKUpper.Route.Marked.RankedNativePayments
public import SKUpper.MarkedAdapters.IncidentSiteAverageV5
public import SKUpper.MarkedAdapters.NativeIncidentRankIntegrabilityV5
public import SKUpper.MarkedAdapters.NativeCanonicalFreshPairV4
public import SKUpper.MarkedAdapters.NativeCanonicalFuturePayoffV4
public import SKUpper.MarkedAdapters.RankedLegalCongruenceV5
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace SKUpper.Marked.IncidentSpatial
open private choice_legalAddress from SKUpper.MarkedAdapters.RoundedRankLawV4

def siteFeatureReceiptV5 (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ} {H : HistoryTree k}
    (P : SourceTest D k) (color : Fin 2) (i : Fin (D.N-1)) (B : AddressedAppend H) : ℝ :=
  rowTestValue D R B.after.original (nativePairPayoffV4 D B P (sourceIncidentFeature D color i))

def expectedIncidentSiteV5 (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ} (H : HistoryTree k)
    (P : SourceTest D k) (color : Fin 2) (i : Fin (D.N-1)) : RankedSourceTests H.vertices k :=
  expectRankedV5 (rawLaw R H.original.level H.original.tree)
    (fun z => scaleRankedV5 (readTreeTest D H.original P z.2) (recordIncidentSlotsV5 D R color i H z))

theorem expectedIncidentSite_legalV5 (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (P : SourceTest D k) (color : Fin 2) (i : Fin (D.N-1))
    (A : AddressedSource D H) (hA : CanonicalAppendGeometry A) :
    LegalRankAgreementV5 D H.skeleton (expectedIncidentSiteV5 D R H P color i)
      (graftSlotsV5 A (siteFeatureReceiptV5 D R P color i) (fun _ => 0)) := by
  let F := sourceIncidentFeature D color i
  let a := choiceAddress D H.skeleton
  constructor
  · intro l m ne
    change _ = if h : l ≠ m then siteFeatureReceiptV5 D R P color i (A.oldPair l m h) else 0
    rw [dite_eq_left ne]
    exact (oldPair_featureMomentV5 D hk A hA R hR P F ne).symm
  · intro l b hb
    obtain ⟨v,hv,ho,he,_,_⟩ := hA.2.1 l b hb
    have eq := oldFresh_conditionalV4 D R hR H (a b) (choice_legalAddress hb) l (A.oldFresh l b) hv ho he P F
    have hP : oldFreshPairPayoffV4 D (A.oldFresh l b) P F = nativePairPayoffV4 D (A.oldFresh l b) P F := by
      funext σ
      exact mul_assoc _ _ _
    rw [hP] at eq
    refine Eq.trans ?_ eq.symm
    apply integral_congr_ae
    exact .of_forall fun z => (mul_assoc _ _ _).symm
  · intro b c hb hc
    obtain ⟨v,w,lv,lw,ev,ew,hs,_,_⟩ := hA.2.2.1 b c hb hc
    exact (nativeFreshPair_conditionalV4 D R hR H (a b) (a c) (choice_legalAddress hb)
      (choice_legalAddress hc) (A.separate b c) lv lw ev ew hs P F).symm
  · intro b hb
    obtain ⟨v,lv,ev,ew,hs,_,_⟩ := hA.2.2.2.1 b hb
    have eq := nativeFreshPair_conditionalV4 D R hR H (a b) (a b) (choice_legalAddress hb)
      (choice_legalAddress hb) (A.same b) lv lv ev ew hs P F
    refine Eq.trans ?_ eq.symm
    apply integral_congr_ae
    exact .of_forall fun z => congrArg (_ * ·) (pow_two _)
  · intro b w hb hw ht
    obtain ⟨v,z,lv,outside,time,_,parent,e₁,e₂,dist,_,_⟩ := hA.2.2.2.2.1 b w hb hw ht
    exact (nativeFuturePair_conditionalV4 D R hR H hk (a b) (choice_legalAddress hb)
      (freeQuantile D w) ht (A.branch b w) lv outside time parent e₁ e₂ dist P F).symm
  · intro w _
    change (∫ z, readTreeTest D H.original P z.2 * 0 ∂rawLaw R H.original.level H.original.tree) = 0
    simp

end SKUpper.Marked.IncidentSpatial
