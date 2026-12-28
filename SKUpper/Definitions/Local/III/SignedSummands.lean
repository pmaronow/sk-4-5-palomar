module
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Native.RowDictionary

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def protectedLabels : Fin 4 ≃ SpinAddress protectedTree where
  toFun i := if i = 0 then .inl (.inl ()) else if i = 1 then .inl (.inr ())
    else if i = 2 then .inr (.inl ()) else .inr (.inr ())
  invFun
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr (.inl _) => 2
    | .inr (.inr _) => 3
  left_inv i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  right_inv a := by
    rcases a with (u | u) | (u | u) <;> cases u <;> rfl

def singleForkTree : FiniteTerminalGenealogy 2 :=
  .advance (.fork (.advance .leaf) (.advance .leaf))

def singleForkLabels : Fin 2 ≃ SpinAddress singleForkTree where
  toFun i := if i = 0 then .inl () else .inr ()
  invFun
    | .inl _ => 0
    | .inr _ => 1
  left_inv i := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> decide
  right_inv a := by rcases a with u | u <;> cases u <;> rfl

def singleForkSchedule (p : Level) : ℕ → Level
  | 0 => 1
  | 1 => p
  | _ => 0

def IsProtectedOriginal (p q : Level) (G : OriginalTree 4) : Prop :=
  ∃ h : Antitone (protectedSchedule p q),
    G = ⟨3, protectedTree, protectedSchedule p q, ⟨h,rfl,rfl⟩, protectedLabels⟩

def IsSingleForkOriginal (p : Level) (G : OriginalTree 2) : Prop :=
  ∃ h : Antitone (singleForkSchedule p),
    G = ⟨2, singleForkTree, singleForkSchedule p, ⟨h,rfl,rfl⟩, singleForkLabels⟩

def withinMoveIntegral {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : ℝ :=
  rankedSourceEvaluation D H.skeleton
    { oldPair := fun i j => if hij : i ≠ j then F (.oldPair i j hij) else 0
      oldFresh := fun i b => F (.oldFresh i b)
      separate := fun b c => F (.separate b c)
      same := fun b => F (.same b)
      branch := fun b w => F (.branch b w)
      independent := fun _ => 0 }

structure ConnectedAppends (D : Trial) (k : ℕ) where
  base : HistoryTree k
  first : AddressedSource D base
  firstGeometry : CanonicalAppendGeometry first
  second : (u : WithinMove base.vertices k) → AddressedSource D (u.apply first).after
  secondGeometry : ∀ u, CanonicalAppendGeometry (second u)

abbrev ConnectedAppends.FirstChoice {D : Trial} {k : ℕ} (A : ConnectedAppends D k) :=
  WithinMove A.base.vertices k

abbrev ConnectedAppends.SecondChoice {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (u : A.FirstChoice) :=
  WithinMove (u.apply A.first).after.vertices (u.apply A.first).arity

structure ConnectedSummand {k : ℕ} (H : HistoryTree k) where
  arity : ℕ
  history : HistoryTree arity
  original : Fin k → Fin arity
  first : Fin arity × Fin arity
  second : Fin arity × Fin arity

def ConnectedAppends.summand {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ConnectedSummand A.base :=
  let U := u.apply A.first
  let V := v.apply (A.second u)
  ⟨V.arity, V.after, V.keep.spin ∘ U.keep.spin, (V.keep.spin U.first,V.keep.spin U.second),
    (V.first,V.second)⟩

def ConnectedAppends.integral {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) : ℝ :=
  withinMoveIntegral (D := D) A.base (fun u =>
    withinMoveIntegral (D := D) (u.apply A.first).after (F u))

def ConnectedSummand.pair {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (left right : Fin k) : Fin 3 → Fin X.arity × Fin X.arity
  | 0 => (X.original left, X.original right)
  | 1 => X.first
  | _ => X.second

def responseScalarRow (D : Trial) : CascadeRow 1 where
  μ := imageProfile D
  s := D.s
  bondVar := fun _ => 0
  bondShift := fun _ => 0
  clock := fun _ w => scalarSpeed D * (w : ℝ)

def scalarPairMoment {k : ℕ} {H : HistoryTree k} (D : Trial) (X : ConnectedSummand H)
    (left right : Fin k) (B : Finset (Fin 3)) : ℝ :=
  let G := X.history.original
  let P := rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree
  ∫ z, ∏ b ∈ B, let ab := X.pair left right b
    let ε := fun i => spinAt (T := G.tree) (E := VectorBrownianSample 1)
      (S := Configuration 1) (G.labels i) z.2
    Paper.spinSign (ε ab.1 0) * Paper.spinSign (ε ab.2 0) ∂P

def scalarSourceCumulant {k : ℕ} {H : HistoryTree k} (D : Trial) (X : ConnectedSummand H)
    (left right : Fin k) : ℝ :=
  let m := scalarPairMoment D X left right
  m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} -
    m {2} * m {0,1} + 2 * m {0} * m {1} * m {2}

def pairMeet {k : ℕ} (G : OriginalTree k) (ab : Fin k × Fin k) : Level :=
  meetLevel G.level (G.labels ab.1) (G.labels ab.2)

def physicalRawPair {k : ℕ} (D : Trial) (G : OriginalTree k) (ab : Fin k × Fin k)
    (σ : Fin k → Configuration D.N) : ℝ :=
  overlap D.N (σ ab.1) (σ ab.2) - expectedSelfOverlap D (pairMeet G ab)

def physicalSummandLaw {k : ℕ} {H : HistoryTree k} (D : Trial)
    (X : ConnectedSummand H) (anchor mate : Fin k) :=
  let G := X.history.original
  observedTreeLaw (physicalRow D) G
    (fun i : Fin 3 => if i = 0 then X.original anchor else if i = 1 then X.first.1 else X.second.1)
    (fun i : Fin 3 => if i = 0 then pairMeet G (X.original anchor, X.original mate)
      else if i = 1 then pairMeet G X.first else pairMeet G X.second)

def physicalSourceMoment {k : ℕ} {H : HistoryTree k} (D : Trial) (X : ConnectedSummand H)
    (anchor mate : Fin k) (F : (Fin X.arity → Configuration D.N) → ℝ) : ℝ :=
  let G := X.history.original
  ∫ z, F z.2.1 * physicalRawPair D G X.first z.2.1 * physicalRawPair D G X.second z.2.1
    ∂physicalSummandLaw D X anchor mate

def sourcePrefactor (D : Trial) (hasProtected : Bool) : ℝ :=
  incidentVariance D ^ 2 / 8 * (if hasProtected then ((D.N:ℝ)-1)/(D.N:ℝ) else 1)

def NamedOriginalFork {k : ℕ} (H : HistoryTree k) (label : ℕ)
    (path : List FieldStep) : Prop :=
  ∃ M ∈ H.marks, M.name = label ∧ M.rank = none ∧
    H.contraction.point path = (M.vertex, H.skeleton.level M.vertex)

def protectedAppendsChoice (D : Trial) (p q : Level) :=
  {A : ConnectedAppends D 4 // IsProtectedOriginal p q A.base.original ∧
    NamedOriginalFork A.base 0 [.advance] ∧
    NamedOriginalFork A.base 1 [.advance,.left,.advance] ∧
    A.base.nextMark = 2}

def singleForkAppendsChoice (D : Trial) (p : Level) :=
  {A : ConnectedAppends D 2 // IsSingleForkOriginal p A.base.original ∧
    NamedOriginalFork A.base 0 [.advance] ∧ A.base.nextMark = 1}

def protectedValue {D : Trial} {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H)
    (σ : Fin X.arity → Configuration D.N) : ℝ :=
  centeredPairClip D q (σ (X.original 2)) (σ (X.original 3))

def connectedQuadraticWith (D : Trial) {k : ℕ} (hasProtected : Bool)
    (A : ConnectedAppends D k) (left right : Fin k)
    (restMoment : ConnectedSummand A.base → ℝ) : ℝ :=
  sourcePrefactor D hasProtected * A.integral (fun u v =>
    let X := A.summand u v
    scalarSourceCumulant D X left right * restMoment X)

def protectedQuadraticWith (D : Trial) (q : Level) (A : ConnectedAppends D 4) : ℝ :=
  connectedQuadraticWith D true A 0 1 (fun X => physicalSourceMoment D X 2 3 (protectedValue q X))

def orderedQuadratic (D : Trial) (p q : Level) : ℝ :=
  if h : Nonempty (protectedAppendsChoice D p q) then
    protectedQuadraticWith D q (Classical.choice h).val
  else 0

def oneOriginalQuadratic (D : Trial) (p : Level) : ℝ :=
  if h : Nonempty (singleForkAppendsChoice D p) then
    let A := (Classical.choice h).val
    sourcePrefactor D false * A.integral (fun u v =>
      let X := A.summand u v
      scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1))
  else 0

def commonFieldPath {j : ℕ} (T : FiniteTerminalGenealogy j) :
    SpinAddress T → SpinAddress T → List FieldStep :=
  match T with
  | .leaf => fun _ _ => []
  | .advance U => fun a b => .advance :: commonFieldPath U a b
  | .fork U V => fun a b =>
    match a, b with
    | .inl l, .inl r => .left :: commonFieldPath U l r
    | .inr l, .inr r => .right :: commonFieldPath V l r
    | _, _ => []
termination_by structural T

def HistoryTree.testedVertex {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k) :
    Fin (H.vertices+1) :=
  (H.contraction.point
    (commonFieldPath H.original.tree (H.original.labels ab.1) (H.original.labels ab.2))).1

inductive TestedOrigin where
  | earlier | later
  | drawn (label : ℕ) (rank : ℝ)
  | unmarked
  deriving DecidableEq

def HistoryTree.testedOrigin {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k) :
    TestedOrigin :=
  let v := H.testedVertex ab
  match H.marks.find? (fun M => decide (M.vertex = v)) with
  | none => .unmarked
  | some M => match M.rank with
    | some w => .drawn M.name w
    | none => if M.name = 0 then .earlier else .later

def isDrawn : TestedOrigin → Bool
  | .drawn _ _ => true
  | _ => false

def repeatedCreation : TestedOrigin → TestedOrigin → Bool
  | .drawn a _, .drawn b _ => decide (a = b)
  | _, _ => false

def choiceRanks {v : ℕ} : AddressChoice v → List ℝ
  | .inl _ => []
  | .inr (_,w) => [w]

def WithinMove.creationRanks {v k : ℕ} : WithinMove v k → List ℝ
  | .oldPair _ _ _ => []
  | .oldFresh _ b => choiceRanks b
  | .separate b c => choiceRanks b ++ choiceRanks c
  | .same b => choiceRanks b
  | .branch b w => choiceRanks b ++ [w]

def oneOriginalBothFreshQuadratic (D : Trial) (p : Level) : ℝ :=
  if h : Nonempty (singleForkAppendsChoice D p) then
    let A := (Classical.choice h).val
    sourcePrefactor D false * A.integral (fun u v =>
      let X := A.summand u v
      if isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second) then
        scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)
      else 0)
  else 0

inductive OverlapPart where
  | prefix | thermal
  deriving DecidableEq

inductive ProtectedPart where
  | whole | projected | privateResidual
  deriving DecidableEq

def enteringSelf (D : Trial) (z : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) : ℝ :=
  (∑ i, (vectorMeasureGradient D.profile.val D.β (oldTime D) z (g,0) (WithLp.toLp 2 x) i)^2) / (D.N:ℝ)

def physicalPairPart {k : ℕ} (D : Trial) (G : OriginalTree k) (ab : Fin k × Fin k)
    (g : Couplings D.N) (σ : Fin k → Configuration D.N) (x : Fin D.N → ℝ) :
    OverlapPart → ℝ
  | .prefix => enteringSelf D (pairMeet G ab) g x - expectedSelfOverlap D (pairMeet G ab)
  | .thermal => overlap D.N (σ ab.1) (σ ab.2) - enteringSelf D (pairMeet G ab) g x

def enteringClip (D : Trial) (q : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) : ℝ :=
  let ν := QuantitativeFollowup.cavityVectorEndpointSpinKernel (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D) q ((g,0),WithLp.toLp 2 x)
  ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
    ν.real {σ} * ν.real {τ} * centeredPairClip D q σ τ

def physicalProtectedPart {D : Trial} {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H)
    (y : ObservedTreeSample D.N X.arity 3) : ProtectedPart → ℝ
  | .whole => protectedValue q X y.2.1
  | .projected => enteringClip D q y.1 (y.2.2 0)
  | .privateResidual => protectedValue q X y.2.1 - enteringClip D q y.1 (y.2.2 0)

def physicalComponentMoment {D : Trial} {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H)
    (a b : OverlapPart) (P : ProtectedPart) : ℝ :=
  let G := X.history.original
  ∫ y, physicalProtectedPart q X y P *
    physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) a *
    physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) b
    ∂physicalSummandLaw D X 2 3

def componentClass (strict : Bool) (O Q : TestedOrigin) (a b : OverlapPart)
    (P : ProtectedPart) : Option (Fin 13) :=
  match O, Q with
  | .unmarked, _ | _, .unmarked => none
  | .drawn l _, .drawn m _ =>
    if l = m ∨ P ≠ .whole then none else
    match a, b with
    | .prefix, .prefix => some 8
    | .thermal, .thermal => some 10
    | _, _ => some 9
  | .drawn _ _, _ =>
    if P = .whole then some (if b = .prefix then 6 else 7) else none
  | _, .drawn _ _ =>
    if P = .whole then some (if a = .prefix then 6 else 7) else none
  | _, _ =>
    match a, b with
    | .prefix, .prefix => if P = .whole then some 0 else none
    | .thermal, .thermal => if P = .whole then some 5 else none
    | .thermal, .prefix =>
      if !strict then (if P = .whole then some 4 else none)
      else if O = .later then (if P = .whole then some 1 else none)
      else if Q = .later then
        (match P with | .whole => none | .projected => some 2 | .privateResidual => some 3)
      else if P = .whole then some 4 else none
    | .prefix, .thermal =>
      if !strict then (if P = .whole then some 4 else none)
      else if Q = .later then (if P = .whole then some 1 else none)
      else if O = .later then
        (match P with | .whole => none | .projected => some 2 | .privateResidual => some 3)
      else if P = .whole then some 4 else none

def componentClassValueWith (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (strict : Bool) (c : Fin 13) : ℝ :=
  sourcePrefactor D true * A.integral (fun u v =>
    let X := A.summand u v
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    scalarSourceCumulant D X 0 1 *
      ([OverlapPart.prefix, .thermal].map (fun a =>
        ([OverlapPart.prefix, .thermal].map (fun b =>
          ([ProtectedPart.whole, .projected, .privateResidual].map (fun P =>
            if componentClass strict O Q a b P = some c then
              physicalComponentMoment (D := D) q X a b P else 0)).sum)).sum)).sum)

def componentClassValue (D : Trial) (p q : Level) (c : Fin 13) : ℝ :=
  if h : Nonempty (protectedAppendsChoice D p q) then
    componentClassValueWith D q (Classical.choice h).val (decide (q < p)) c
  else 0

def rawReuseMoment (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  physicalSourceMoment D X 2 3 (protectedValue q X)

def isCrossing (D : Trial) (p q : Level) (ranks : List ℝ) : Prop :=
  ∃ w ∈ ranks, freeQuantile D w ∈ Icc q p

def rawReuseValue (D : Trial) (A : ConnectedAppends D 4)
    (mask : (u : A.FirstChoice) → A.SecondChoice u → Prop)
    (pay : (u : A.FirstChoice) → A.SecondChoice u → ℝ) : ℝ :=
  sourcePrefactor D true * A.integral (fun u v =>
    let X := A.summand u v
    if repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) ∧
        mask u v then
      scalarSourceCumulant D X 0 1 * pay u v
    else 0)

def retimeExterior (p q r : Level) : Level :=
  if r ∈ Icc q p then q else r

def collapsedReuseMoment (D : Trial) (p q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  let G := X.history.original
  let L := retimeExterior p q ∘ G.level
  let P := rawLaw (physicalRow D) L G.tree
  ∫ y, let σ := fun i => spinAt (T := G.tree) (E := VectorBrownianSample D.N)
         (S := Configuration D.N) (G.labels i) y.2
       let centered := fun ab : Fin X.arity × Fin X.arity =>
         overlap D.N (σ ab.1) (σ ab.2) - expectedSelfOverlap D (retimeExterior p q (pairMeet G ab))
       protectedValue q X σ * centered X.first * centered X.second ∂P

def firstCrossingReuseWith (D : Trial) (p q : Level) (A : ConnectedAppends D 4) : ℝ :=
  rawReuseValue D A (fun u _ => isCrossing D p q u.creationRanks) (rawReuseMoment D q A)

def secondCrossingReuseWith (D : Trial) (p q : Level) (A : ConnectedAppends D 4) : ℝ :=
  rawReuseValue D A (fun u v => ¬ isCrossing D p q u.creationRanks ∧
    isCrossing D p q v.creationRanks) (rawReuseMoment D q A)

def offStripReuseWith (D : Trial) (p q : Level) (A : ConnectedAppends D 4)
    (pay : (u : A.FirstChoice) → A.SecondChoice u → ℝ) : ℝ :=
  rawReuseValue D A (fun u v => ¬ isCrossing D p q u.creationRanks ∧
    ¬ isCrossing D p q v.creationRanks) pay

def withProtectedAppends (D : Trial) (p q : Level) (pay : ConnectedAppends D 4 → ℝ) : ℝ :=
  if h : Nonempty (protectedAppendsChoice D p q) then pay (Classical.choice h).val else 0

def crossingReuseDifference (D : Trial) (p q : Level) (second : Bool) : ℝ :=
  let pay := if second then secondCrossingReuseWith D p q else firstCrossingReuseWith D p q
  withProtectedAppends D q q pay - withProtectedAppends D p q pay

def fusionReuseDifference (D : Trial) (p q : Level) : ℝ :=
  withProtectedAppends D q q (fun A => offStripReuseWith D p q A (rawReuseMoment D q A)) -
  withProtectedAppends D p q (fun A => offStripReuseWith D p q A (collapsedReuseMoment D p q A))

def matchedReuseDifference (D : Trial) (p q : Level) : ℝ :=
  withProtectedAppends D p q (fun A => offStripReuseWith D p q A (fun u v =>
    collapsedReuseMoment D p q A u v - rawReuseMoment D q A u v))

def responseWeight (D : Trial) (z : Level × Level) : ℝ :=
  D.ρ / multiplierGap D z.2

def weightedResponseIntegral (D : Trial) (π : Measure (Level × Level))
    (test : Level × Level → ℝ) : ℝ :=
  ∫ z, responseWeight D z * test z ∂π

def signedClassIntegrand (D : Trial) (c : Fin 13) (z : Level × Level) : ℝ :=
  let p := z.1
  let q := z.2
  if p = q then 0
  else if c = 11 then
    crossingReuseDifference D p q false + crossingReuseDifference D p q true +
      fusionReuseDifference D p q
  else if c = 12 then matchedReuseDifference D p q
  else componentClassValue D q q c - componentClassValue D p q c

def signedClassIntegral (D : Trial) (c : Fin 13) (π : Measure (Level × Level)) : ℝ :=
  weightedResponseIntegral D π (signedClassIntegrand D c)

def signedClassPrice (D : Trial) (c : Fin 13) (π : Measure (Level × Level))
    (_threshold : ℝ) : ℝ :=
  signedClassIntegral D c π

def tiedClassFive (D : Trial) (π : Measure (Level × Level)) : ℝ :=
  weightedResponseIntegral D π (fun z => componentClassValue D z.2 z.2 4)

end SKUpper
