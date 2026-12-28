module
public import SKUpper.Statements.III.ClassifySignedTermsParts
public import SKUpper.Definitions.Local.III.ProtectedReuseSelectionV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open FourPapersCommon

namespace SKUpper
namespace ProtectedReuseChoiceV2

def signedClass {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q)
    (c : Fin 13) : ℝ :=
  if c = 11 then A.crossing false + A.crossing true + A.fusion
  else if c = 12 then A.matched
  else componentClassValueWith D q A.tied.val false c -
    componentClassValueWith D q A.strict.val true c

def quadraticDifference {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q) : ℝ :=
  protectedQuadraticWith D q A.tied.val - protectedQuadraticWith D q A.strict.val

private theorem tiedClass_no_three (O Q : TestedOrigin) (a b : OverlapPart)
    (P : ProtectedPart) : componentClass false O Q a b P ≠ some (3 : Fin 13) := by
  cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;> simp [componentClass]

theorem tiedClassThree_zero {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q) :
    componentClassValueWith D q A.tied.val false 3 = 0 := by
  classical
  simp [componentClassValueWith, tiedClass_no_three, ConnectedAppends.integral,
    withinMoveIntegral, rankedSourceEvaluation]

private theorem sum_class_indicator (tag : Option (Fin 13)) (x : ℝ) :
    (∑ c : Fin 13, if tag = some c then x else 0) = if tag.isSome then x else 0 := by
  cases tag <;> simp

def classifiedParts (strict : Bool) (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) (c : Fin 13) : ℝ :=
  ([OverlapPart.prefix, .thermal].map (fun a =>
    ([OverlapPart.prefix, .thermal].map (fun b =>
      ([ProtectedPart.whole, .projected, .privateResidual].map (fun P =>
        if componentClass strict O Q a b P = some c then f a b P else 0)).sum)).sum)).sum

private def wholeParts (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) : ℝ :=
  (f .prefix .prefix .whole + f .prefix .thermal .whole) +
    (f .thermal .prefix .whole + f .thermal .thermal .whole)

private theorem classify_marked_parts (strict : Bool) (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ)
    (splitProtected : ∀ a b, f a b .projected + f a b .privateResidual = f a b .whole)
    (hO : O ≠ .unmarked) (hQ : Q ≠ .unmarked) :
    (∑ c : Fin 13, classifiedParts strict O Q f c) +
      (if repeatedCreation O Q then wholeParts f else 0) = wholeParts f := by
  classical
  simp only [classifiedParts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.sum_add_distrib, sum_class_indicator]
  cases O <;> cases Q <;> cases strict <;>
    simp_all [componentClass, repeatedCreation, wholeParts]
  all_goals split_ifs <;> simp_all

private theorem classify_unmarked_parts (strict : Bool) (Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) (c : Fin 13) :
    classifiedParts strict .unmarked Q f c = 0 := by
  simp [classifiedParts, componentClass]

private theorem classify_unmarked_parts_right (strict : Bool) (O : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) (c : Fin 13) :
    classifiedParts strict O .unmarked f c = 0 := by
  cases O <;> simp [classifiedParts, componentClass]

private theorem componentClass_excludes_reuse (strict : Bool) (O Q : TestedOrigin)
    (a b : OverlapPart) (P : ProtectedPart) :
    componentClass strict O Q a b P ≠ some (11 : Fin 13) ∧
      componentClass strict O Q a b P ≠ some (12 : Fin 13) := by
  cases strict <;> cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;>
    simp [componentClass]

private theorem componentClassValueWith_of_excluded (D : Trial) (q : Level)
    (B : ConnectedAppends D 4) (strict : Bool) (c : Fin 13)
    (hc : ∀ O Q a b P, componentClass strict O Q a b P ≠ some c) :
    componentClassValueWith D q B strict c = 0 := by
  classical
  simp [componentClassValueWith, hc, ConnectedAppends.integral,
    withinMoveIntegral, rankedSourceEvaluation]

private theorem signedClass_sum {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q) :
    (∑ c : Fin 13, A.signedClass c) =
      (∑ c : Fin 13, componentClassValueWith D q A.tied.val false c) -
      (∑ c : Fin 13, componentClassValueWith D q A.strict.val true c) +
      (A.crossing false + A.crossing true + A.fusion) + A.matched := by
  classical
  have hz11 (B : ConnectedAppends D 4) (strict : Bool) :
      componentClassValueWith D q B strict 11 = 0 :=
    componentClassValueWith_of_excluded D q B strict 11
      (fun O Q a b P => (componentClass_excludes_reuse strict O Q a b P).1)
  have hz12 (B : ConnectedAppends D 4) (strict : Bool) :
      componentClassValueWith D q B strict 12 = 0 :=
    componentClassValueWith_of_excluded D q B strict 12
      (fun O Q a b P => (componentClass_excludes_reuse strict O Q a b P).2)
  have h (c : Fin 13) : A.signedClass c =
      componentClassValueWith D q A.tied.val false c - componentClassValueWith D q A.strict.val true c +
      (if c = 11 then A.crossing false + A.crossing true + A.fusion else 0) +
      (if c = 12 then A.matched else 0) := by
    by_cases h₁ : c = 11
    · subst c
      simp [signedClass, hz11]
    · by_cases h₂ : c = 12
      · subst c
        simp [signedClass, hz12]
      · simp [signedClass, h₁, h₂]
  simp [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]

def physicalPartTest (D : Trial) {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H)
    (a b : OverlapPart) (P : ProtectedPart) (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  physicalProtectedPart q X y P *
    physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) a *
    physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) b

private theorem physicalComponentMoment_split (D : Trial) {H : HistoryTree 4}
    (q : Level) (X : ConnectedSummand H)
    (hi : ∀ a b P, Integrable (physicalPartTest D q X a b P) (physicalSummandLaw D X 2 3)) :
    let f := physicalComponentMoment (D := D) q X
    (∀ a b, f a b .projected + f a b .privateResidual = f a b .whole) ∧
      wholeParts f = physicalSourceMoment D X 2 3 (protectedValue q X) := by
  have moment (a b : OverlapPart) (P : ProtectedPart) :
      physicalComponentMoment (D := D) q X a b P =
        ∫ y, physicalPartTest D q X a b P y ∂physicalSummandLaw D X 2 3 := rfl
  dsimp only
  constructor
  · intro a b
    simp only [moment]
    rw [← integral_add (hi a b .projected) (hi a b .privateResidual)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [physicalPartTest, physicalProtectedPart]
    ring
  · simp only [wholeParts, moment]
    have h₀ := hi .prefix .prefix .whole
    have h₁ := hi .prefix .thermal .whole
    have h₂ := hi .thermal .prefix .whole
    have h₃ := hi .thermal .thermal .whole
    rw [← integral_add h₀ h₁, ← integral_add h₂ h₃]
    have hsum := (integral_add (h₀.add h₁) (h₂.add h₃)).symm
    simp only [Pi.add_apply] at hsum
    rw [hsum]
    unfold physicalSourceMoment
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [physicalPartTest, physicalProtectedPart, physicalPairPart, physicalRawPair]
    ring

private theorem classify_physical_summand (D : Trial) {H : HistoryTree 4}
    (q : Level) (X : ConnectedSummand H) (strict : Bool)
    (hi : ∀ a b P, Integrable (physicalPartTest D q X a b P) (physicalSummandLaw D X 2 3)) :
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    let raw := physicalSourceMoment D X 2 3 (protectedValue q X)
    (∑ c : Fin 13, classifiedParts strict O Q (physicalComponentMoment (D := D) q X) c) +
      (if repeatedCreation O Q then raw else 0) +
      (if O = .unmarked ∨ Q = .unmarked then raw else 0) = raw := by
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  let f := physicalComponentMoment (D := D) q X
  let raw := physicalSourceMoment D X 2 3 (protectedValue q X)
  change (∑ c : Fin 13, classifiedParts strict O Q f c) +
    (if repeatedCreation O Q then raw else 0) +
    (if O = .unmarked ∨ Q = .unmarked then raw else 0) = raw
  obtain ⟨hsplit, hwhole⟩ := physicalComponentMoment_split D q X hi
  by_cases hO : O = .unmarked
  · simp [hO, classify_unmarked_parts, repeatedCreation]
  · by_cases hQ : Q = .unmarked
    · have hreuse : repeatedCreation O .unmarked = false := by
        cases O <;> rfl
      simp [hQ, hreuse, classify_unmarked_parts_right]
    · change wholeParts f = raw at hwhole
      rw [← hwhole]
      simpa [hO, hQ] using classify_marked_parts strict O Q f hsplit hO hQ

def WithinMoveIntegrable {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : Prop :=
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  (∀ i, Integrable (fun a => F (.oldFresh i a)) ω) ∧
    ((∀ᵐ a ∂ω, Integrable (fun b => F (.separate a b)) ω) ∧
      Integrable (fun a => ∫ b, F (.separate a b) ∂ω) ω) ∧
    Integrable (fun a => cdf D (choiceAddress D H.skeleton a).2 * F (.same a)) ω ∧
    ((∀ᵐ a ∂ω, Integrable (fun w => F (.branch a w)) (ν a)) ∧
      Integrable (fun a => ∫ w, F (.branch a w) ∂(ν a)) ω)

private theorem nestedIntegral_finsetSum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : α → Measure β) (s : Finset ι) (F : ι → α → β → ℝ)
    (h : ∀ i ∈ s, (∀ᵐ a ∂μ, Integrable (F i a) (ν a)) ∧
      Integrable (fun a => ∫ b, F i a b ∂(ν a)) μ) :
    (∫ a, (∫ b, ∑ i ∈ s, F i a b ∂(ν a)) ∂μ) =
      ∑ i ∈ s, ∫ a, (∫ b, F i a b ∂(ν a)) ∂μ := by
  have hinner : ∀ᵐ a ∂μ, ∀ i ∈ s, Integrable (F i a) (ν a) :=
    (Filter.eventually_all_finset s).2 (fun i hi => (h i hi).1)
  calc
    _ = ∫ a, ∑ i ∈ s, ∫ b, F i a b ∂(ν a) ∂μ :=
      integral_congr_ae (hinner.mono (fun a ha => integral_finsetSum s ha))
    _ = _ := integral_finsetSum s (fun i hi => (h i hi).2)

private theorem withinMoveIntegral_finsetSum {ι : Type*} {D : Trial} {k : ℕ}
    (H : HistoryTree k) (s : Finset ι) (F : ι → WithinMove H.vertices k → ℝ)
    (h : ∀ i ∈ s, WithinMoveIntegrable (D := D) H (F i)) :
    withinMoveIntegral (D := D) H (fun u => ∑ i ∈ s, F i u) =
      ∑ i ∈ s, withinMoveIntegral (D := D) H (F i) := by
  classical
  let ω := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hold (a b : Fin k) :
      (if a = b then 0 else if hab : a ≠ b then ∑ i ∈ s, F i (.oldPair a b hab) else 0) =
        ∑ i ∈ s, if a = b then 0 else if hab : a ≠ b then F i (.oldPair a b hab) else 0 := by
    by_cases hab : a = b <;> simp [hab]
  have holdFresh (a : Fin k) : (∫ b, ∑ i ∈ s, F i (.oldFresh a b) ∂ω) =
      ∑ i ∈ s, ∫ b, F i (.oldFresh a b) ∂ω :=
    integral_finsetSum s (fun i hi => (h i hi).1 a)
  have hsep := nestedIntegral_finsetSum ω (fun _ => ω) s (fun i a b => F i (.separate a b))
    (fun i hi => (h i hi).2.1)
  have hsame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * (∑ i ∈ s, F i (.same a)) ∂ω) =
      ∑ i ∈ s, ∫ a, cdf D (choiceAddress D H.skeleton a).2 * F i (.same a) ∂ω := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum s (fun i hi => (h i hi).2.2.1)
  have hbranch := nestedIntegral_finsetSum ω ν s (fun i a w => F i (.branch a w))
    (fun i hi => (h i hi).2.2.2)
  dsimp only [ω, ν] at holdFresh hsep hsame hbranch
  dsimp only [withinMoveIntegral, rankedSourceEvaluation]
  rw [hsep, hsame, hbranch]
  simp only [hold, holdFresh, integral_zero, mul_zero, add_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := s)]

private theorem connectedAppends_integral_finsetSum {ι : Type*} {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (s : Finset ι)
    (F : ι → (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (hinner : ∀ i ∈ s, ∀ u, WithinMoveIntegrable (D := D) (u.apply A.first).after (F i u))
    (houter : ∀ i ∈ s, WithinMoveIntegrable (D := D) A.base
      (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (F i u))) :
    A.integral (fun u v => ∑ i ∈ s, F i u v) = ∑ i ∈ s, A.integral (F i) := by
  have h (u : A.FirstChoice) := withinMoveIntegral_finsetSum (D := D) (u.apply A.first).after s
    (fun i => F i u) (fun i hi => hinner i hi u)
  unfold ConnectedAppends.integral
  simp_rw [h]
  exact withinMoveIntegral_finsetSum (D := D) A.base s _ houter

abbrev AppendPayoff {D : Trial} (A : ConnectedAppends D 4) :=
  (u : A.FirstChoice) → A.SecondChoice u → ℝ

def AppendIntegrable {D : Trial} (A : ConnectedAppends D 4) (F : AppendPayoff A) : Prop :=
  (∀ u, WithinMoveIntegrable (D := D) (u.apply A.first).after (F u)) ∧
    WithinMoveIntegrable (D := D) A.base
      (fun u => withinMoveIntegral (D := D) (u.apply A.first).after (F u))

theorem appendIntegral_add {D : Trial} (A : ConnectedAppends D 4)
    (F G : AppendPayoff A) (hF : AppendIntegrable A F) (hG : AppendIntegrable A G) :
    A.integral (fun u v => F u v + G u v) = A.integral F + A.integral G := by
  let H : Fin 2 → AppendPayoff A := ![F, G]
  have hH (i : Fin 2) : AppendIntegrable A (H i) := by
    fin_cases i
    · exact hF
    · exact hG
  have h := connectedAppends_integral_finsetSum A Finset.univ H
    (fun i _ => (hH i).1) (fun i _ => (hH i).2)
  simpa only [Fin.sum_univ_two, H, Matrix.cons_val_zero, Matrix.cons_val_one] using h

def componentPayoff (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (strict : Bool) (c : Fin 13) : AppendPayoff A := fun u v =>
  let X := A.summand u v
  scalarSourceCumulant D X 0 1 * classifiedParts strict
    (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
    (physicalComponentMoment (D := D) q X) c

def repeatedPayoff (D : Trial) (A : ConnectedAppends D 4)
    (mask : (u : A.FirstChoice) → A.SecondChoice u → Prop)
    (pay : AppendPayoff A) : AppendPayoff A := by
  classical
  exact fun u v =>
    let X := A.summand u v
    if repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) ∧
        mask u v then scalarSourceCumulant D X 0 1 * pay u v else 0

def unmarkedPayoff (D : Trial) (q : Level) (A : ConnectedAppends D 4) : AppendPayoff A :=
  fun u v =>
    let X := A.summand u v
    if X.history.testedOrigin X.first = .unmarked ∨ X.history.testedOrigin X.second = .unmarked
    then scalarSourceCumulant D X 0 1 * rawReuseMoment D q A u v else 0

set_option maxHeartbeats 800000 in
private theorem quadratic_partition_with_remainder (D : Trial) (q : Level)
    (A : ConnectedAppends D 4) (strict : Bool)
    (hphysical : ∀ u v a b P, let X := A.summand u v
      Integrable (physicalPartTest D q X a b P) (physicalSummandLaw D X 2 3))
    (hcomponent : ∀ c, AppendIntegrable A (componentPayoff D q A strict c))
    (hrepeated : AppendIntegrable A (repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D q A)))
    (hunmarked : AppendIntegrable A (unmarkedPayoff D q A)) :
    protectedQuadraticWith D q A =
      (∑ c : Fin 13, componentClassValueWith D q A strict c) +
      rawReuseValue D A (fun _ _ => True) (rawReuseMoment D q A) +
      sourcePrefactor D true * A.integral (unmarkedPayoff D q A) := by
  classical
  let F : Fin 13 ⊕ Bool → AppendPayoff A :=
    Sum.elim (componentPayoff D q A strict) (fun b => if b then
      repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D q A) else unmarkedPayoff D q A)
  have hF (i : Fin 13 ⊕ Bool) : AppendIntegrable A (F i) := by
    rcases i with c | b
    · exact hcomponent c
    · cases b
      · exact hunmarked
      · exact hrepeated
  have hsummand (u : A.FirstChoice) (v : A.SecondChoice u) :
      (∑ i : Fin 13 ⊕ Bool, F i u v) =
        scalarSourceCumulant D (A.summand u v) 0 1 * rawReuseMoment D q A u v := by
    have h := classify_physical_summand D q (A.summand u v) strict (hphysical u v)
    change _ = _ at h
    simp only [F, Fintype.sum_sum_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ite_false, ite_true]
    simp only [componentPayoff, repeatedPayoff, unmarkedPayoff, and_true, ← Finset.mul_sum]
    simpa only [rawReuseMoment, mul_add, mul_ite, mul_zero, add_assoc] using
      congrArg (fun x => scalarSourceCumulant D (A.summand u v) 0 1 * x) h
  have hsum := connectedAppends_integral_finsetSum A Finset.univ F
    (fun i _ => (hF i).1) (fun i _ => (hF i).2)
  simp_rw [hsummand] at hsum
  change _ = (∑ c : Fin 13, sourcePrefactor D true * A.integral (componentPayoff D q A strict c)) +
    sourcePrefactor D true * A.integral (repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D q A)) + _
  simpa only [F, Fintype.sum_sum_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false, ite_true, protectedQuadraticWith, connectedQuadraticWith,
    rawReuseMoment, mul_add, Finset.mul_sum, add_assoc] using
    congrArg (fun x => sourcePrefactor D true * x) hsum

private theorem withinMoveIntegral_neg {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) :
    withinMoveIntegral (D := D) H (fun u => -F u) = -withinMoveIntegral (D := D) H F := by
  classical
  have hold (i j : Fin k) :
      (if i = j then 0 else if hij : i ≠ j then -F (.oldPair i j hij) else 0) =
        -(if i = j then 0 else if hij : i ≠ j then F (.oldPair i j hij) else 0) := by
    by_cases hij : i = j <;> simp [hij]
  simp only [withinMoveIntegral, rankedSourceEvaluation, hold, Finset.sum_neg_distrib,
    integral_neg, mul_neg, integral_zero, mul_zero, add_zero]
  ring

private theorem connectedAppends_integral_neg {D : Trial} (A : ConnectedAppends D 4)
    (F : AppendPayoff A) : A.integral (fun u v => -F u v) = -A.integral F := by
  unfold ConnectedAppends.integral
  simp_rw [withinMoveIntegral_neg]

def reusePieces (D : Trial) (p q : Level) (A : ConnectedAppends D 4) (retime : Bool)
    (c : Fin 4) : AppendPayoff A :=
  let raw := rawReuseMoment D q A
  let collapsed := collapsedReuseMoment D p q A
  let first (u : A.FirstChoice) := isCrossing D p q u.creationRanks
  let second (u : A.FirstChoice) (v : A.SecondChoice u) := isCrossing D p q v.creationRanks
  let off (u : A.FirstChoice) (v : A.SecondChoice u) := ¬first u ∧ ¬second u v
  if c = 0 then repeatedPayoff D A (fun u _ => first u) raw
  else if c = 1 then repeatedPayoff D A (fun u v => ¬first u ∧ second u v) raw
  else if c = 2 then repeatedPayoff D A off (if retime then collapsed else raw)
  else if retime then fun u v => -repeatedPayoff D A off (fun u v => collapsed u v - raw u v) u v
  else fun _ _ => 0

private theorem sum_reusePieces (D : Trial) (p q : Level) (A : ConnectedAppends D 4)
    (retime : Bool) (u : A.FirstChoice) (v : A.SecondChoice u) :
    (∑ c : Fin 4, reusePieces D p q A retime c u v) =
      repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D q A) u v := by
  classical
  cases retime <;>
    by_cases hr : repeatedCreation ((A.summand u v).history.testedOrigin (A.summand u v).first)
      ((A.summand u v).history.testedOrigin (A.summand u v).second) = true <;>
    by_cases h₁ : isCrossing D p q u.creationRanks <;>
    by_cases h₂ : isCrossing D p q v.creationRanks <;>
    simp [Fin.sum_univ_four, reusePieces, repeatedPayoff, *]
  all_goals ring

private theorem rawReuse_partition (D : Trial) (p q : Level) (A : ConnectedAppends D 4)
    (retime : Bool) (h : ∀ c, AppendIntegrable A (reusePieces D p q A retime c)) :
    rawReuseValue D A (fun _ _ => True) (rawReuseMoment D q A) =
      firstCrossingReuseWith D p q A + secondCrossingReuseWith D p q A +
        (if retime then offStripReuseWith D p q A (collapsedReuseMoment D p q A) -
          offStripReuseWith D p q A (fun u v => collapsedReuseMoment D p q A u v -
            rawReuseMoment D q A u v) else offStripReuseWith D p q A (rawReuseMoment D q A)) := by
  have hsum := connectedAppends_integral_finsetSum A Finset.univ (reusePieces D p q A retime)
    (fun i _ => (h i).1) (fun i _ => (h i).2)
  simp_rw [sum_reusePieces] at hsum
  have h₀ : sourcePrefactor D true * A.integral (reusePieces D p q A retime 0) =
      firstCrossingReuseWith D p q A := rfl
  have h₁ : sourcePrefactor D true * A.integral (reusePieces D p q A retime 1) =
      secondCrossingReuseWith D p q A := rfl
  calc
    _ = ∑ i : Fin 4, sourcePrefactor D true * A.integral (reusePieces D p q A retime i) := by
      rw [← Finset.mul_sum, ← hsum]
      rfl
    _ = _ := by
      rw [Fin.sum_univ_four, h₀, h₁]
      cases retime
      · have h₂ : sourcePrefactor D true * A.integral (reusePieces D p q A false 2) =
            offStripReuseWith D p q A (rawReuseMoment D q A) := rfl
        have h₃ : A.integral (reusePieces D p q A false 3) = 0 := by
          change A.integral (fun _ _ => 0) = 0
          simp [ConnectedAppends.integral, withinMoveIntegral, rankedSourceEvaluation]
        simp [h₂, h₃, add_assoc]
      · have h₂ : sourcePrefactor D true * A.integral (reusePieces D p q A true 2) =
            offStripReuseWith D p q A (collapsedReuseMoment D p q A) := rfl
        have h₃ : sourcePrefactor D true * A.integral (reusePieces D p q A true 3) =
            -offStripReuseWith D p q A (fun u v => collapsedReuseMoment D p q A u v -
              rawReuseMoment D q A u v) := by
          change sourcePrefactor D true * A.integral (fun u v => -repeatedPayoff D A
            (fun u v => ¬isCrossing D p q u.creationRanks ∧ ¬isCrossing D p q v.creationRanks)
            (fun u v => collapsedReuseMoment D p q A u v - rawReuseMoment D q A u v) u v) = _
          rw [connectedAppends_integral_neg, mul_neg]
          rfl
        simp [h₂, h₃, sub_eq_add_neg, add_assoc]

structure PartitionIntegrability (D : Trial) (p q : Level) (A : ConnectedAppends D 4)
    (strict : Bool) : Prop where
  physical : ∀ u v a b P, let X := A.summand u v
    Integrable (physicalPartTest D q X a b P) (physicalSummandLaw D X 2 3)
  component : ∀ c, AppendIntegrable A (componentPayoff D q A strict c)
  repeated : AppendIntegrable A (repeatedPayoff D A (fun _ _ => True) (rawReuseMoment D q A))
  unmarked : AppendIntegrable A (unmarkedPayoff D q A)
  reuse : ∀ c, AppendIntegrable A (reusePieces D p q A strict c)

theorem signedClass_sum_with_remainder {D : Trial} {p q : Level}
    (A : ProtectedReuseChoiceV2 D p q)
    (hstrict : PartitionIntegrability D p q A.strict.val true)
    (htied : PartitionIntegrability D p q A.tied.val false) :
    (∑ c : Fin 13, A.signedClass c) = A.quadraticDifference -
      sourcePrefactor D true *
        (A.tied.val.integral (unmarkedPayoff D q A.tied.val) -
          A.strict.val.integral (unmarkedPayoff D q A.strict.val)) := by
  have hAQ := quadratic_partition_with_remainder D q A.strict.val true
    hstrict.physical hstrict.component hstrict.repeated hstrict.unmarked
  have hBQ := quadratic_partition_with_remainder D q A.tied.val false
    htied.physical htied.component htied.repeated htied.unmarked
  have hAR := rawReuse_partition D p q A.strict.val true hstrict.reuse
  have hBR := rawReuse_partition D p q A.tied.val false htied.reuse
  simp at hAR hBR
  rw [A.signedClass_sum]
  simp only [crossing, fusion, matched, quadraticDifference, Bool.false_eq_true, ite_false, ite_true,
    mul_sub]
  linarith only [hAQ, hBQ, hAR, hBR]

theorem signedClass_partition {D : Trial} {p q : Level}
    (A : ProtectedReuseChoiceV2 D p q)
    (hstrict : PartitionIntegrability D p q A.strict.val true)
    (htied : PartitionIntegrability D p q A.tied.val false)
    (hunmarked : A.tied.val.integral (unmarkedPayoff D q A.tied.val) =
      A.strict.val.integral (unmarkedPayoff D q A.strict.val)) :
    (∑ c : Fin 13, A.signedClass c) = A.quadraticDifference := by
  simpa only [hunmarked, sub_self, mul_zero, sub_zero] using
    A.signedClass_sum_with_remainder hstrict htied

end ProtectedReuseChoiceV2

def pairedSignedClassV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (z : Level × Level) : ℝ :=
  protectedReuseOnV2 selection (fun A => A.signedClass c) z.1 z.2

def pairedSignedClassIntegralV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (c : Fin 13) (π : Measure (Level × Level)) : ℝ :=
  weightedResponseIntegral D π (pairedSignedClassV2 selection c)

def pairedQuadraticDifferenceV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) : ℝ :=
  protectedReuseOnV2 selection ProtectedReuseChoiceV2.quadraticDifference z.1 z.2

theorem pairedSignedClassV2_eleven {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) :
    pairedSignedClassV2 selection 11 z =
      pairedCrossingReuseDifferenceV2 selection z.1 z.2 false +
        pairedCrossingReuseDifferenceV2 selection z.1 z.2 true +
        pairedFusionReuseDifferenceV2 selection z.1 z.2 := by
  classical
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 <;>
    simp [pairedSignedClassV2, pairedCrossingReuseDifferenceV2, pairedFusionReuseDifferenceV2,
      protectedReuseOnV2, hz, ProtectedReuseChoiceV2.signedClass]

theorem pairedSignedClassV2_twelve {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) :
    pairedSignedClassV2 selection 12 z = pairedMatchedReuseDifferenceV2 selection z.1 z.2 := by
  classical
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 <;>
    simp [pairedSignedClassV2, pairedMatchedReuseDifferenceV2,
      protectedReuseOnV2, hz, ProtectedReuseChoiceV2.signedClass]

def PairedSignedPartitionSourceStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (p q : Level)
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (selection : ProtectedReuseSelectionV2 D),
    SectionFive D K tag → IsPrescribed D p → IsPrescribed D q →
    let A := selection p q hq hqp hp
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A.strict.val true ∧
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A.tied.val false ∧
    A.tied.val.integral (ProtectedReuseChoiceV2.unmarkedPayoff D q A.tied.val) =
      A.strict.val.integral (ProtectedReuseChoiceV2.unmarkedPayoff D q A.strict.val)

def ClassifySignedTermsPairedPartitionV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (p q : Level)
    (selection : ProtectedReuseSelectionV2 D),
    SectionFive D K tag → IsPrescribed D p → IsPrescribed D q → q ≤ p →
    (∑ c : Fin 13, pairedSignedClassV2 selection c (p,q)) =
      pairedQuadraticDifferenceV2 selection (p,q)

theorem classifySignedTermsPairedPartitionV2_of_source
    (source : PairedSignedPartitionSourceStatement) :
    ClassifySignedTermsPairedPartitionV2Statement := by
  intro D K tag p q selection hD hp hq hqp
  rcases hqp.eq_or_lt with heq | hlt
  · subst q
    simp [pairedSignedClassV2, pairedQuadraticDifferenceV2, protectedReuseOnV2]
  · have hq₀ : 0 < q := hq.2.1
    have hp₁ : p < 1 := hp.2.2
    have hactive : 0 < q ∧ q < p ∧ p < 1 := ⟨hq₀, hlt, hp₁⟩
    obtain ⟨hstrict, htied, hunmarked⟩ := source D K tag p q hq₀ hlt hp₁ selection hD hp hq
    simpa only [pairedSignedClassV2, pairedQuadraticDifferenceV2, protectedReuseOnV2,
      dite_eq_left hactive] using
      (selection p q hq₀ hlt hp₁).signedClass_partition hstrict htied hunmarked

end SKUpper
