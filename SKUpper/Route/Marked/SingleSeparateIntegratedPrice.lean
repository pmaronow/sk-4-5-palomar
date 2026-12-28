module
public import SKUpper.Route.Marked.SingleSeparateChildIntegral
public import SKUpper.Route.Marked.SingleSeparateFirstChildren
public import SKUpper.Route.Marked.SingleSeparateChildSections
public import SKUpper.Route.Marked.SingleSeparateCurrentTransition
public import SKUpper.Route.Marked.TaggedFirstRankClosed
public import SKUpper.Route.TaggedSingleChildFirstSeparateOuter
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon QuantitativePaper
open scoped Classical
namespace SKUpper.Route
open TaggedEarlierV3 TaggedLaterV3
open private taggedClock freeMeasure_atomless from SKUpper.Assemblies.III.TaggedLaterV3
open private sectionFive_positive_time from SKUpper.Assemblies.III.TaggedDisconnectedV3
set_option backward.isDefEq.respectTransparency false

def singleSeparateIntegratedRead {D : Trial} {k : ℕ} (H : HistoryTree k)
    (q : Fin (H.vertices+1)) (R : SingleFirstSeparateChildRoster H.skeleton q) : ℝ :=
  let T := H.skeleton
  let a := varianceMap D (T.level q)
  oldAndCurrentIntegral (D := D) H (fun v => scalarColumnTransition D 0 a (fun x =>
    singleSeparateCurrentRead (D := D) H q (fun i => (R.C i).value D T q i x)
      (scalarColumnGradient D a x) (fun i => (R.C i).old D T q i 0 x)
      (fun i => (R.C i).rank D T q i 0 x) v) 0)

theorem singleSeparateIntegratedRead_eq_jets {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (dom : SectionFive D K tag)
    {k : ℕ} (H : HistoryTree k) (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1)
    (R : SingleFirstSeparateChildRoster H.skeleton q) :
    singleSeparateIntegratedRead (D := D) H q R =
      scalarColumnTransition D 0 (varianceMap D (H.skeleton.level q))
        (fun x => childPairCoefficient
          (R.indices.map fun i => childJetAt ((R.C i).value D H.skeleton q i) x)) 0 := by
  let T := H.skeleton
  let a := varianceMap D (T.level q)
  let m := scalarColumnGradient D a
  let e := fun i => (R.C i).value D T q i
  let old := fun x i => (R.C i).old D T q i 0 x
  let rank := fun x i => (R.C i).rank D T q i 0 x
  have cl := taggedClock Marked.trialVarianceTransportV4 htag dom
  have hρ := sectionFive_positive_time dom
  have atom := freeMeasure_atomless compensatedSourceMarkedLimitWithAtoms_of_deps htag dom
  have raw := (compensatedSourceMarkedLimitWithAtoms_of_deps.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1
  have fits (i) : (R.C i).Fits T q i := by
    by_cases hi : i ∈ taggedVertexChildren T q
    · exact R.fits i hi
    · rw [R.off_children _ hi]
      trivial
  have d (x i) (hi : i ∈ taggedVertexChildren T q) :
      HasDerivAt (e i) (singleSeparateEndpointScore (D := D) H (old x) (rank x) i -
        cdf D (T.level q) * m x * e i x) x :=
    (R.C i).hasDerivAt_centered D T q i cl taggedChildScalarFlow dom.2.1 hρ hi (fits i) (raw _) 0 x
  have result := singleSeparateCurrent_transition_eq_childDerivatives H q hq (atom _) cl.1.2.2.1
    m e old rank (fun x i _ l => (R.C i).old_of_not_on D T q i (fits i) 0 x l) d
    (tiedFourGradientJet_measurable D a).fst (fun i => (R.C i).measurable_value D T q i)
    (fun i l => (R.C i).measurable_old D T q i hρ 0 l)
    (fun i => (R.C i).measurable_rank_of_fits D T q i cl hρ (fits i) 0)
    (fun x => (tiedFourGradientJet_bound D a x).1)
    (fun i x => (R.C i).norm_value_le_one D T q i cl.1.2.2.1 x)
    (fun x i l => (R.C i).norm_old_le_one D T q i hρ 0 x l)
    (fun x i b => (R.C i).norm_rank_le_one_of_fits D T q i cl hρ (fits i) 0 x b)
  refine result.trans (congrArg (fun f => scalarColumnTransition D 0 a f 0) (funext fun x => ?_))
  apply taggedChildPairSum_eq_roster (taggedVertexChildren T q) R.indices R.nodup R.indices_mem
  intro i _ no
  rw [show e i = fun _ => (1 : ℝ) by unfold e; rw [R.off_indices i no]; rfl]
  simp

theorem singleSeparate_integratedFirstRoster {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (dom : SectionFive D K tag) {p : Level} (hp : p ∈ physicalInterior)
    (A : singleForkAppendsChoice D p) (b c : AddressChoice A.val.base.vertices)
    (hb : legalChoice D A.val.base.skeleton b) (hc : legalChoice D A.val.base.skeleton c)
    (bt : (choiceAddress D A.val.base.skeleton b).2 < (1 : Level))
    (ct : (choiceAddress D A.val.base.skeleton c).2 < (1 : Level))
    (paid : (singleForkFirstLocation A b).pays (singleForkFirstLocation A c)) :
    let U := A.val.first.separate b c
    let q := U.keep.vertex (singleTaggedVertex A)
    ∃ R : SingleFirstSeparateChildRoster U.after.skeleton q,
      singleSeparateIntegratedRead (D := D) U.after q R =
        scalarColumnTransition D 0 (varianceMap D p) (singleFirstSeparateReadout A b c) 0 := by
  intro U q
  have cl := taggedClock Marked.trialVarianceTransportV4 htag dom
  obtain ⟨level,⟨ordB,ordC⟩,R,hjets⟩ := singleFirstSeparateChildRoster A hp b c hb hc bt ct paid
  refine ⟨R,(singleSeparateIntegratedRead_eq_jets htag dom U.after q (level.trans_lt hp.2) R).trans ?_⟩
  rw [level]
  apply congrArg (fun f => scalarColumnTransition D 0 (varianceMap D p) f 0)
  funext x
  rw [hjets x,singleStrictFirstPair_childJet cl.1 _ _ ordB x,singleStrictFirstPair_childJet cl.1 _ _ ordC x,
    singleFirstSeparateReadout_eq_childPairCoefficient A hp b c x]
  rfl

end SKUpper.Route
