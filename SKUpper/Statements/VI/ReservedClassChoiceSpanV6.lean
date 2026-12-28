module
public import SKUpper.Statements.VI.ReservedClassReadoutV5

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

structure RankedSourceReadoutBorelV6 {v k : ℕ} (F : RankedSourceTests v k) : Prop where
  oldFresh : ∀ i, Measurable (F.oldFresh i)
  separate : Measurable (Function.uncurry F.separate)
  same : Measurable F.same
  branch : Measurable (Function.uncurry F.branch)

def reservedObservedRelabelV6 {m k l : ℕ} (e : Fin k ≃ Fin l) :
    ObservedTreeSample m l 3 → ObservedTreeSample m k 3 :=
  fun y => (y.1, y.2.1 ∘ e, y.2.2)

structure ReservedClassTermRelabelV6 (D : Trial) (strict : Bool) (c : Fin 13) {H J : HistoryTree 4}
    (X : ConnectedSummand H) (Y : ConnectedSummand J) where
  spin : Fin X.arity ≃ Fin Y.arity
  original : ∀ i, spin (X.original i) = Y.original i
  first : (spin X.first.1, spin X.first.2) = Y.first
  second : (spin X.second.1, spin X.second.2) = Y.second
  meets : ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (spin i,spin j)
  selected : ∀ a b p,
    (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b p = some c) ↔
    (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b p = some c)
  physical : (physicalSummandLaw D Y 2 3).map (reservedObservedRelabelV6 spin) =
    physicalSummandLaw D X 2 3

def reservedClassTermValueV6 (D : Trial) (q : Level) (strict : Bool) (c : Fin 13)
    {H : HistoryTree 4} (X : ConnectedSummand H) : ℝ :=
  let O := X.history.testedOrigin X.first
  let Q := X.history.testedOrigin X.second
  scalarSourceCumulant D X 0 1 *
    ([OverlapPart.prefix, .thermal].map (fun a =>
      ([OverlapPart.prefix, .thermal].map (fun b =>
        ([ProtectedPart.whole, .projected, .privateResidual].map (fun p =>
          if componentClass strict O Q a b p = some c then
            physicalComponentMoment (D := D) q X a b p else 0)).sum)).sum)).sum

def WithinMove.mapNamesV6 {u v k l : ℕ} (e : Fin k ≃ Fin l) (f : AddressChoice u → AddressChoice v) :
    WithinMove u k → WithinMove v l
  | .oldPair i j ne => .oldPair (e i) (e j) (fun h => ne (e.injective h))
  | .oldFresh i a => .oldFresh (e i) (f a)
  | .separate a b => .separate (f a) (f b)
  | .same a => .same (f a)
  | .branch a w => .branch (f a) w

def withinMoveReadoutV6 {u k : ℕ} (F : WithinMove u k → ℝ) : RankedSourceTests u k where
  oldPair i j := if h : i ≠ j then F (.oldPair i j h) else 0
  oldFresh i a := F (.oldFresh i a)
  separate a b := F (.separate a b)
  same a := F (.same a)
  branch a w := F (.branch a w)
  independent := fun _ => 0

structure ReservedWithinMoveAEV6 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (Q : WithinMove H.vertices k → Prop) : Prop where
  oldPair : ∀ i j h, Q (.oldPair i j h)
  oldFresh : ∀ i, ∀ᵐ a ∂addressRankMeasure D H.skeleton, Q (.oldFresh i a)
  separate : ∀ᵐ a ∂addressRankMeasure D H.skeleton,
    ∀ᵐ b ∂addressRankMeasure D H.skeleton, Q (.separate a b)
  same : ∀ᵐ a ∂addressRankMeasure D H.skeleton,
    cdf D (choiceAddress D H.skeleton a).2 ≠ 0 → Q (.same a)
  branch : ∀ᵐ a ∂addressRankMeasure D H.skeleton,
    ∀ᵐ w ∂(freeRanks D.s).restrict {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      Q (.branch a w)

structure ReservedMoveTransportV6 (D : Trial) {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l) where
  name : Fin k ≃ Fin l
  rank : AddressChoice H.vertices → AddressChoice J.vertices
  measurableRank : Measurable rank
  rankLaw : (addressRankMeasure D H.skeleton).map rank = addressRankMeasure D J.skeleton
  levels : ∀ᵐ x ∂addressRankMeasure D H.skeleton,
    (choiceAddress D H.skeleton x).2 = (choiceAddress D J.skeleton (rank x)).2

def ReservedMoveTransportV6.move {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (M : ReservedMoveTransportV6 D H J) : WithinMove H.vertices k → WithinMove J.vertices l :=
  WithinMove.mapNamesV6 M.name M.rank

structure ReservedConnectedMoveTransportV6 (D : Trial) (strict : Bool) (c : Fin 13)
    (A B : ConnectedAppends D 4) where
  first : ReservedMoveTransportV6 D A.base B.base
  second : ReservedWithinMoveAEV6 D A.base (fun u =>
    ∃ next : ReservedMoveTransportV6 D (u.apply A.first).after ((first.move u).apply B.first).after,
      ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
        Nonempty (ReservedClassTermRelabelV6 D strict c (A.summand u v)
          (B.summand (first.move u) (next.move v)))))

def ReservedWithinMoveBorelV6 (D : Trial) {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : Prop :=
  ∃ G : WithinMove H.vertices k → ℝ,
    RankedSourceReadoutBorelV6 (withinMoveReadoutV6 G) ∧
    ReservedWithinMoveAEV6 D H (fun u => G u = F u)

def reservedClassInnerV6 {D : Trial} (A : ConnectedAppends D 4) (q : Level)
    (strict : Bool) (c : Fin 13) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  reservedClassTermValueV6 D q strict c (A.summand u v)

def reservedClassOuterV6 {D : Trial} (A : ConnectedAppends D 4) (q : Level)
    (strict : Bool) (c : Fin 13) (u : A.FirstChoice) : ℝ :=
  withinMoveIntegral (D := D) (u.apply A.first).after (reservedClassInnerV6 A q strict c u)

structure ReservedConnectedClassBorelV6 {D : Trial} (B : ConnectedAppends D 4)
    (q : Level) (strict : Bool) (c : Fin 13) : Prop where
  inner : ReservedWithinMoveAEV6 D B.base (fun u =>
    ReservedWithinMoveBorelV6 D (u.apply B.first).after (reservedClassInnerV6 B q strict c u))
  outer : ReservedWithinMoveBorelV6 D B.base (reservedClassOuterV6 B q strict c)

structure ReservedClassChoiceSpanV6 {D : Trial} (q : Level) (strict : Bool) (c : Fin 13)
    (A B : ConnectedAppends D 4) where
  common : ConnectedAppends D 4
  fromOld : ReservedConnectedMoveTransportV6 D strict c A common
  fromPaired : ReservedConnectedMoveTransportV6 D strict c B common
  borel : ReservedConnectedClassBorelV6 common q strict c

def ReservedClassReadoutChoiceSpanV6Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) i E precision X,
    ReservedTrialTestV2On D K i E precision X → orderedTest X ≠ 0 →
    ∀ B : ℝ, ReservedExteriorOn D i X B →
    ∀ (P : ReservedPairedAppendsV3 D reservedClassExteriorV5),
      ReservedClassRankChartsV5 D (orderedTest X) P →
      ∀ r : ReservedClassReadoutV5, ∀ᵐ z ∂orderedTest X, ∀ hz : z ∈ reservedClassExteriorV5,
        let p := if r.tied then z.2 else z.1
        ∀ h : Nonempty (protectedAppendsChoice D p z.2),
          Nonempty (ReservedClassChoiceSpanV6 z.2 (!r.tied) r.classNumber (Classical.choice h).val
            (P.appends r.tied ⟨z,hz⟩))

end SKUpper
