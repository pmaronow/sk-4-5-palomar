module
public import SKUpper.Route.TaggedSingleChildSame
public import SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.TaggedLaterV3
import SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.Assemblies.III.RouteTiedTaggedSixSpins
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route
open Marked TaggedEarlierV3 TaggedLaterV3
open private commonPointGeometry legalMoveAppendMarks from SKUpper.Assemblies.III.TaggedEarlierV3
open private CommonTaggedFork commonTaggedFork_same from SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
open private OriginalNamesAt.keep from SKUpper.Assemblies.III.RouteTiedTaggedSame
open private sixOriginal sixMeet sixSigns sixConditionalSigns
  from SKUpper.Assemblies.III.RouteTiedTaggedSixSpins
open private imageOriginal from SKUpper.Assemblies.III.RouteSingleForkScalarProduct
open private responseScalarRow_admissible taggedClock from SKUpper.Assemblies.III.TaggedLaterV3
open private scalarField scalarField_measurable scalarRootField_map scalarTransitionKernel_expectation
  scalarTerminal_sign_eq_gradient from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

def singleSameSameSummand {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    ConnectedSummand A.val.base :=
  let i := singleTaggedVertex A
  let u : A.val.FirstChoice := .same (.inl i)
  let U := u.apply A.val.first
  A.val.summand u (.same (.inl (U.keep.vertex i)))

private def singleSameSameLabels {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    Fin 6 → Fin (singleSameSameSummand A).arity :=
  let X := singleSameSameSummand A
  ![X.original 0,X.original 1,X.first.1,X.first.2,X.second.1,X.second.2]

private theorem singleSameSameLabels_injective {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    Function.Injective (singleSameSameLabels A) := by
  let i := singleTaggedVertex A
  let u : A.val.FirstChoice := .same (.inl i)
  let U := u.apply A.val.first
  let c : AddressChoice U.after.vertices := Sum.inl (U.keep.vertex i)
  let V := (A.val.second u).same c
  obtain ⟨_,_,f₁,f₂,_,_,_⟩ := A.val.firstGeometry.2.2.2.1 (.inl i) trivial
  obtain ⟨_,_,s₁,s₂,_,_,_⟩ := (A.val.secondGeometry u).2.2.2.1 c trivial
  have h₁ (l : Fin 2) : U.keep.spin l ≠ U.first := f₁.1 l
  have h₂ (l : Fin 2) : U.keep.spin l ≠ U.second := f₂.1 l
  have g₁ (l : Fin U.arity) : V.keep.spin l ≠ V.first := s₁.1 l
  have g₂ (l : Fin U.arity) : V.keep.spin l ≠ V.second := s₂.1 l
  have hs : V.first ≠ V.second := V.distinct
  have hf : U.first ≠ U.second := U.distinct
  intro a b eq
  have h : singleSameSameLabels A =
      ![V.keep.spin (U.keep.spin 0),V.keep.spin (U.keep.spin 1),V.keep.spin U.first,
        V.keep.spin U.second,V.first,V.second] := rfl
  rw [h] at eq
  fin_cases a <;> fin_cases b <;> first | rfl | (
    first
    | exact (g₁ _ eq).elim
    | exact (g₂ _ eq).elim
    | exact (g₁ _ eq.symm).elim
    | exact (g₂ _ eq.symm).elim
    | exact (hs eq).elim
    | exact (hs eq.symm).elim
    | exact (hf (V.keep.spin_injective eq)).elim
    | exact (hf (V.keep.spin_injective eq.symm)).elim
    | exact (h₁ _ (V.keep.spin_injective eq)).elim
    | exact (h₂ _ (V.keep.spin_injective eq)).elim
    | exact (h₁ _ (V.keep.spin_injective eq.symm)).elim
    | exact (h₂ _ (V.keep.spin_injective eq.symm)).elim
    | exact (Fin.zero_ne_one (U.keep.spin_injective (V.keep.spin_injective eq))).elim
    | exact (Fin.zero_ne_one (U.keep.spin_injective (V.keep.spin_injective eq.symm))).elim)

private theorem singleSameSame_contacts {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) (i j : Fin (singleSameSameSummand A).arity) (hne : i ≠ j) :
    pairMeet (singleSameSameSummand A).history.original (i,j) = p := by
  let H := A.val.base
  obtain ⟨_,ha,hb,_⟩ := commonPointGeometry H.contraction 0 1
  have ht : CommonTaggedFork H (singleTaggedVertex A) p := by
    refine ⟨singleTaggedVertex_level A, ?_, ?_⟩
    · intro l
      fin_cases l <;> assumption
    · intro l m hne
      change pairMeet A.val.base.original (l,m) = p
      rw [A.property.1.2]
      fin_cases l <;> fin_cases m <;> first | contradiction | rfl
  let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
  have hFirst := commonTaggedFork_same A.val.firstGeometry ht hp
  have hSecond := commonTaggedFork_same (A.val.secondGeometry u) hFirst hp
  exact hSecond.meets i j hne

private theorem singleSameSame_scalarLaw {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p < 1) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let μ := rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R
    scalarPairMoment D (singleSameSameSummand A) 0 1 {0,1,2} =
      ∫ x, (∫ s, scalarSign s ∂rowTerminalFromV3 R a x)^6 ∂μ := by
  dsimp only
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let X := singleSameSameSummand A
  let G := X.history.original
  let mono := clock.1.2.2.2.2.1.monotone
  let G' := imageOriginal D G mono clock.1.2.2.2.2.2.1 clock.1.2.2.2.2.2.2.1
  let read := singleSameSameLabels A
  let star := sixOriginal (varianceMap D p)
  have inj := singleSameSameLabels_injective A
  have ht (i j : Fin 6) : pairMeet G' (read i,read j) = pairMeet star (i,j) := by
    rw [show pairMeet star (i,j) = _ from sixMeet (varianceMap D p) i j]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,pairMeet,meetLevel,observationCommonLevel_self,G'.schedule.2.1]
    · exact (congrArg (varianceMap D) (singleSameSame_contacts A hp (read i) (read j) (fun e => h (inj e)))).trans
        (ite_eq_right h).symm
  have law := selectedTerminalLaw_eq_of_meets R hR G' star read id (by decide)
    (fun i j => ⟨fun h => inj h,fun h => congrArg read h⟩) ht
  have mr : Measurable (fun (z : RawSample 1 G.tree) i => spinAt (G.labels (read i)) z.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree _).comp measurable_snd
  have hv : scalarPairMoment D X 0 1 {0,1,2} = ∫ σ, sixSigns σ ∂selectedTerminalLaw R G' read := by
    unfold selectedTerminalLaw
    change _ = ∫ σ, sixSigns σ ∂(rawLaw R (varianceMap D ∘ G.level) G.tree).map
      (fun (z : RawSample 1 G.tree) i => spinAt (G.labels (read i)) z.2)
    rw [integral_map mr.aemeasurable (measurable_of_finite sixSigns).aestronglyMeasurable]
    unfold scalarPairMoment
    dsimp only
    apply integral_congr_ae
    filter_upwards [] with z
    let get := fun i : Fin X.arity => spinAt (G.labels i) z.2
    change (∏ b ∈ ({0,1,2} : Finset (Fin 3)),
      scalarSign (get (X.pair 0 1 b).1) * scalarSign (get (X.pair 0 1 b).2)) =
      sixSigns (fun i => get (read i))
    rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    exact (mul_assoc _ _ _).symm
  change scalarPairMoment D X 0 1 {0,1,2} = _
  rw [hv,law]
  exact sixConditionalSigns D hR _

theorem singleSameSame_scalarMoment_eq_transition {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p < 1)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let i := singleTaggedVertex A
    let u : A.val.FirstChoice := .same (.inl i)
    let U := u.apply A.val.first
    let X := A.val.summand u (.same (.inl (U.keep.vertex i)))
    let a := varianceMap D p
    scalarPairMoment D X 0 1 {0,1,2} =
      scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0 := by
  dsimp only
  change scalarPairMoment D (singleSameSameSummand A) 0 1 {0,1,2} = _
  rw [singleSameSame_scalarLaw A hp clock]
  let a := varianceMap D p
  let v (x : ℝ) := scalarColumnGradient D a x ^ 6
  have hv : Measurable v :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable.pow_const _
  let law := rowFieldEndpointV3 (responseScalarRow D) 0 a ∘ₘ rootEntranceLaw (responseScalarRow D)
  have read (x : RowEntrance 1) :
      (∫ s, scalarSign s ∂rowTerminalFromV3 (responseScalarRow D) a x)^6 = v (scalarField x) :=
    congrArg (fun y : ℝ => y^6) (scalarTerminal_sign_eq_gradient flow D hN clock a x)
  calc
    _ = ∫ x, v (scalarField x) ∂law := integral_congr_ae (.of_forall read)
    _ = _ := by
      unfold law
      rw [← integral_map scalarField_measurable.aemeasurable hv.aestronglyMeasurable,
        scalarRootField_map D clock a,
        scalarTransitionKernel_expectation D clock.1.2.2.1 0 a a.property.1 v hv]
      rfl

theorem singleTaggedSecondSame_eq_updatedAtom {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior)
    (hatom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ p) :
    let i := singleTaggedVertex A
    let u : A.val.FirstChoice := .same (.inl i)
    restrictedSecondMoment A.val 0 1 p u =
      restrictedSecondMomentWithoutSame A.val 0 1 p u +
      3 * cdf D p ^ 2 * scalarPairMoment D (singleSameSameSummand A) 0 1 {0,1,2} := by
  intro i u
  let U := u.apply A.val.first
  let j := U.keep.vertex i
  obtain ⟨_,hm,hd⟩ := legalMoveAppendMarks A.val.firstGeometry u (by trivial)
  have named := (singleTaggedVertex_originalNames A).keep U hm hd
  have hi : U.after.skeleton.level j = p := by
    have h := U.keep.same_time (i,A.val.base.skeleton.level i) (Or.inl rfl)
    rw [U.keep.keep_vertex, show A.val.base.skeleton.level i = p from singleTaggedVertex_level A] at h
    exact h
  have hSum := taggedSameIntegral_eq_structuralAtom (Nat.zero_lt_of_lt U.first.isLt)
    (A.val.secondGeometry u) named hi hatom
    (fun c => scalarPairMoment D (A.val.summand u (.same c)) 0 1 {0,1,2})
  have hdeg : outgoingCount U.after.skeleton j = 4 := by
    exact (structuralSame_degree A.val.first A.val.firstGeometry i
      ((singleTaggedVertex_level A).trans_lt hp.2)).trans (congrArg (· + 2) (singleTaggedVertex_degree A hp))
  rw [hdeg] at hSum
  unfold restrictedSecondMoment restrictedSecondMomentWithoutSame oldAndCurrentIntegral
  dsimp only
  rw [show (∫ c, cdf D (choiceAddress D U.after.skeleton c).2 *
      (if atOriginalTag (A.val.summand u (.same c)).history (A.val.summand u (.same c)).second p then
        scalarPairMoment D (A.val.summand u (.same c)) 0 1 {0,1,2} else 0)
      ∂addressRankMeasure D U.after.skeleton) = _ from hSum]
  simp only [mul_zero,integral_zero,add_zero]
  change _ + ((4 : ℝ)-1) * cdf D p ^ 2 * _ = _ + 3 * cdf D p ^ 2 * _
  norm_num
  exact Or.inl rfl

def SingleTaggedSameOtherUpdatedV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
        let a := varianceMap D p
        let u : A.val.FirstChoice := .same (.inl (singleTaggedVertex A))
        restrictedSecondMomentWithoutSame A.val 0 1 p u =
          scalarColumnTransition D 0 a (fun x => 12 * deriv (scalarColumnGradient D a) x ^ 2 *
            scalarColumnGradient D a x ^ 2) 0 -
          3 * cdf D p ^ 2 * scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0

theorem singleTaggedSameUpdated_of_otherRows (flow : PhysicalColumnScalarFlowProductStatement)
    (variance : VarianceMapTransportStatement) (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (other : SingleTaggedSameOtherUpdatedV1Statement) : SingleTaggedSameUpdatedV1Statement := by
  intro D K tag htag dom p hp A
  have atom := (source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1 p
  have hp1 : p < (1 : Level) := hp.2.2
  rw [singleTaggedSecondSame_eq_updatedAtom A hp.2 atom,
    show scalarPairMoment D (singleSameSameSummand A) 0 1 {0,1,2} = _ from
      singleSameSame_scalarMoment_eq_transition A hp1 flow dom.2.1 (taggedClock variance htag dom),
    other D K tag htag dom p hp A]
  ring

end SKUpper.Route
