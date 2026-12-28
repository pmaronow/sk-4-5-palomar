module
public import SKUpper.Assemblies.VI.ReservedStrictEarlyBranchGeometryV1
public import SKUpper.Assemblies.VI.ReservedOffStemConditionalKernelV1
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
public import SKUpper.Assemblies.VI.ReservedRawFixedJointSeedV1
import all SKUpper.Assemblies.III.ReservedPrivateForkGeometryV6
import all SKUpper.Assemblies.VI.ReservedReplacementTransportV11

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

def strictEarlyBranchFutureTreeV1 : FiniteTerminalGenealogy 3 :=
  .advance (.fork (.advance (.advance .leaf)) (.advance (.advance .leaf)))

def strictEarlyBranchOriginalTreeV1 : FiniteTerminalGenealogy 3 :=
  .fork (.advance (.advance (.fork (.advance .leaf) (.advance .leaf))))
    (.fork (.advance (.advance (.advance .leaf))) (.advance (.advance (.advance .leaf))))

def strictEarlyBranchTreeV1 : FiniteTerminalGenealogy 4 :=
  .advance (.fork strictEarlyBranchFutureTreeV1 strictEarlyBranchOriginalTreeV1)

def strictEarlyBranchClockV1 (p q r : Level) : ℕ → Level
  | 0 => 1
  | 1 => p
  | 2 => r
  | 3 => q
  | _ => 0

theorem strictEarlyBranchClock_antitoneV1 {p q r : Level} (hqr : q ≤ r) (hrp : r ≤ p) :
    Antitone (strictEarlyBranchClockV1 p q r) := by
  apply antitone_nat_of_succ_le
  intro i
  match i with
  | 0 => exact p.property.2
  | 1 => exact hrp
  | 2 => exact hqr
  | 3 => exact q.property.1
  | _ + 4 => exact le_rfl

def strictEarlyBranchNativeRolesV1 {D : Trial} (M : Marked.SourceMoves D 4) :
    Fin 4 ⊕ Bool → Fin M.reservedSummand.arity
  | .inl i => M.reservedSummand.original i
  | .inr false => M.reservedSummand.second.1
  | .inr true => M.reservedSummand.second.2

def strictEarlyBranchReferenceRolesV1 : (Fin 4 ⊕ Bool) ≃ SpinAddress strictEarlyBranchTreeV1 where
  toFun := fun role => match role with
    | .inl i => if i = 0 then .inr (.inl (.inl ⟨⟩)) else
        if i = 1 then .inr (.inl (.inr ⟨⟩)) else
          if i = 2 then .inr (.inr (.inl ⟨⟩)) else .inr (.inr (.inr ⟨⟩))
    | .inr false => .inl (.inl ⟨⟩)
    | .inr true => .inl (.inr ⟨⟩)
  invFun := fun path => match path with
    | .inr (.inl (.inl _)) => .inl 0
    | .inr (.inl (.inr _)) => .inl 1
    | .inr (.inr (.inl _)) => .inl 2
    | .inr (.inr (.inr _)) => .inl 3
    | .inl (.inl _) => .inr false
    | .inl (.inr _) => .inr true
  left_inv := by
    rintro (i | (_ | _))
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro ((⟨⟩ | ⟨⟩) | ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩))) <;> rfl

private theorem pairMeet_diagonal {k : ℕ} (G : OriginalTree k) (i : Fin k) : pairMeet G (i,i) = 1 := by
  have h {d : ℕ} (T : FiniteTerminalGenealogy d) (a : SpinAddress T) :
      observationCommonLevel T a a = 0 := by
    induction T with
    | leaf => rfl
    | advance U ih => exact ih a
    | fork U V hu hv =>
      rcases a with a | a
      · exact hu a
      · exact hv a
  rw [pairMeet, meetLevel, h, G.schedule.2.1]

private theorem pairMeet_swap {k : ℕ} (G : OriginalTree k) (i j : Fin k) :
    pairMeet G (i,j) = pairMeet G (j,i) :=
  meetLevel_commV3 G.level G.tree _ _

theorem strictEarlyBranchRoles_bijectiveV1 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hq1 : q < 1) (hFuture : q < freeQuantile D w) :
    Function.Bijective (strictEarlyBranchNativeRolesV1 (strictEarlyBranchMovesV1 A.val w)) := by
  let M := strictEarlyBranchMovesV1 A.val w
  let X := M.reservedSummand
  let G := X.history.original
  let U := M.first
  let V := M.second
  obtain ⟨hOld,_,hFirst,hSecond,_⟩ := strictEarlyBranch_nativeGeometryV1 A hw hFuture
  change X.first = _ at hOld
  change ∀ i : Fin 4, pairMeet G (X.second.1,X.original i) = q at hFirst
  change ∀ i : Fin 4, pairMeet G (X.second.2,X.original i) = q at hSecond
  have hN₁ (i : Fin 4) : X.second.1 ≠ X.original i := by
    intro hi
    have h := hFirst i
    rw [← hi, pairMeet_diagonal] at h
    exact hq1.ne h.symm
  have hN₂ (i : Fin 4) : X.second.2 ≠ X.original i := by
    intro hi
    have h := hSecond i
    rw [← hi, pairMeet_diagonal] at h
    exact hq1.ne h.symm
  have hInj : Function.Injective X.original := V.keep.spin_injective.comp U.keep.spin_injective
  have hNew : X.second.1 ≠ X.second.2 := V.distinct
  constructor
  · intro i j h
    rcases i with i | (_ | _) <;> rcases j with j | (_ | _)
    · exact congrArg Sum.inl (hInj h)
    · exact (hN₁ i h.symm).elim
    · exact (hN₂ i h.symm).elim
    · exact (hN₁ j h).elim
    · rfl
    · exact (hNew h).elim
    · exact (hN₂ j h).elim
    · exact (hNew h.symm).elim
    · rfl
  · intro i
    rcases V.exhaustive i with ⟨j,rfl⟩ | rfl | rfl
    · rcases U.exhaustive j with ⟨k,rfl⟩ | rfl | rfl
      · exact ⟨.inl k,rfl⟩
      · exact ⟨.inl 0,(congrArg Prod.fst hOld).symm⟩
      · exact ⟨.inl 1,(congrArg Prod.snd hOld).symm⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩

def strictEarlyBranchReferenceV1 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hq1 : q < 1) (hFuture : q < freeQuantile D w) (hLate : freeQuantile D w ≤ p) :
    OriginalTree (strictEarlyBranchMovesV1 A.val w).reservedSummand.arity where
  depth := 4
  tree := strictEarlyBranchTreeV1
  level := strictEarlyBranchClockV1 p q (freeQuantile D w)
  schedule := ⟨strictEarlyBranchClock_antitoneV1 hFuture.le hLate, rfl,rfl⟩
  labels := (Equiv.ofBijective _ (strictEarlyBranchRoles_bijectiveV1 A hw hq1 hFuture)).symm.trans
    strictEarlyBranchReferenceRolesV1

theorem strictEarlyBranch_observedLaw_eq_referenceV1 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hq1 : q < 1) (hFuture : q < freeQuantile D w) (hLate : freeQuantile D w ≤ p)
    {l : ℕ} (path : Fin l → Fin (strictEarlyBranchMovesV1 A.val w).reservedSummand.arity)
    (mark : Fin l → Level) :
    let M := strictEarlyBranchMovesV1 A.val w
    let G := M.reservedSummand.history.original
    let J := strictEarlyBranchReferenceV1 A hw hq1 hFuture hLate
    observedTreeLaw (physicalRow D) G path mark = observedTreeLaw (physicalRow D) J path mark := by
  intro M G J
  let X := M.reservedSummand
  let U := M.first
  let V := M.second
  let r := freeQuantile D w
  let roles := Equiv.ofBijective (strictEarlyBranchNativeRolesV1 M)
    (strictEarlyBranchRoles_bijectiveV1 A hw hq1 hFuture)
  have hKeep (i j : Fin 4) : pairMeet G (X.original i, X.original j) = pairMeet A.val.base.original (i,j) :=
    (PrivateForkGeometry.pairMeet_keep sameOriginalTerminal_of_contraction V.keep
      (U.keep.spin i) (U.keep.spin j)).trans
      (PrivateForkGeometry.pairMeet_keep sameOriginalTerminal_of_contraction U.keep i j)
  obtain ⟨_,hPaid,hFirst,hSecond,_⟩ := strictEarlyBranch_nativeGeometryV1 A hw hFuture
  change pairMeet G X.second = r at hPaid
  change ∀ i : Fin 4, pairMeet G (X.second.1,X.original i) = q at hFirst
  change ∀ i : Fin 4, pairMeet G (X.second.2,X.original i) = q at hSecond
  have hRoles (i : Fin 4 ⊕ Bool) : J.labels (roles i) = strictEarlyBranchReferenceRolesV1 i := by
    change strictEarlyBranchReferenceRolesV1 (roles.symm (roles i)) = _
    rw [Equiv.symm_apply_apply]
  apply observedRecordSubdivisionV3 D.N _ l (physicalRow D) (physicalSourceRow_admissible D) G J
  intro i j
  obtain ⟨i,rfl⟩ := roles.surjective i
  obtain ⟨j,rfl⟩ := roles.surjective j
  rw [hRoles i,hRoles j]
  rcases i with i | (_ | _) <;> rcases j with j | (_ | _)
  · change pairMeet G (X.original i,X.original j) = _
    rw [hKeep, A.property.1.2]
    fin_cases i <;> fin_cases j <;> rfl
  · change pairMeet G (X.original i,X.second.1) = _
    rw [pairMeet_swap G, hFirst]
    fin_cases i <;> rfl
  · change pairMeet G (X.original i,X.second.2) = _
    rw [pairMeet_swap G, hSecond]
    fin_cases i <;> rfl
  · change pairMeet G (X.second.1,X.original j) = _
    rw [hFirst]
    fin_cases j <;> rfl
  · change pairMeet G (X.second.1,X.second.1) = _
    rw [pairMeet_diagonal]
    rfl
  · exact hPaid
  · change pairMeet G (X.second.2,X.original j) = _
    rw [hSecond]
    fin_cases j <;> rfl
  · change pairMeet G (X.second.2,X.second.1) = _
    rw [pairMeet_swap G]
    exact hPaid
  · change pairMeet G (X.second.2,X.second.2) = _
    rw [pairMeet_diagonal]
    rfl

abbrev StrictEarlyBranchRetainedV1 (D : Trial) := RowEntrance D.N × (Fin D.N → ℝ)

abbrev StrictEarlyBranchSiblingRecordV1 (D : Trial) :=
  Records (VectorBrownianSample D.N) (Configuration D.N) strictEarlyBranchOriginalTreeV1

def strictEarlyBranchRetainedReadV1 (D : Trial) {k : ℕ} (z : ObservedTreeSample D.N k 3) :
    StrictEarlyBranchRetainedV1 D := ((z.1,z.2.2 0),z.2.2 2)

def strictEarlyBranchSiblingTerminalV1 (D : Trial) (a : ℝ) (p q r : Level)
    (z : StrictEarlyBranchRetainedV1 D × StrictEarlyBranchSiblingRecordV1 D) : ℝ :=
  let field := fieldAlong (physicalRow D) (strictEarlyBranchClockV1 p q r)
    strictEarlyBranchOriginalTreeV1 (.inl (.inl ⟨⟩)) z.1.1.2 z.2 p
  let sides := (spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inl ⟨⟩)) z.2,
    spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inr ⟨⟩)) z.2)
  rawFixedJointExterior D a q p (((z.1.1,field),z.1.1.2),sides)

theorem measurable_strictEarlyBranchSiblingTerminalV1 (D : Trial) (a : ℝ) (p q r : Level) :
    Measurable (strictEarlyBranchSiblingTerminalV1 D a p q r) := by
  let B := StrictEarlyBranchRetainedV1 D × StrictEarlyBranchSiblingRecordV1 D
  have hF : Measurable (fun z : B => fieldAlong (physicalRow D) (strictEarlyBranchClockV1 p q r)
    strictEarlyBranchOriginalTreeV1 (.inl (.inl ⟨⟩)) z.1.1.2 z.2 p) :=
    (measurable_fieldAlong (physicalRow D) (strictEarlyBranchClockV1 p q r)
    strictEarlyBranchOriginalTreeV1 (.inl (.inl ⟨⟩)) p).comp
    (measurable_fst.fst.snd.prodMk measurable_snd)
  have hS : Measurable (fun z : B =>
    (spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inl ⟨⟩)) z.2,
      spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inr ⟨⟩)) z.2)) :=
    ((measurable_observationLeafSpin strictEarlyBranchOriginalTreeV1 (.inr (.inl ⟨⟩))).prodMk
    (measurable_observationLeafSpin strictEarlyBranchOriginalTreeV1 (.inr (.inr ⟨⟩)))).comp
    measurable_snd
  exact (measurable_rawFixedJointExterior D a q p).comp
    (((measurable_fst.fst.prodMk hF).prodMk measurable_fst.fst.snd).prodMk hS)

def strictEarlyBranchRawKernelV1 (D : Trial) (a : ℝ) (p q r : Level) :
    Kernel (StrictEarlyBranchRetainedV1 D) ℝ :=
  let sch := strictEarlyBranchClockV1 p q r
  let κ := (rowRecordKernel (physicalRow D) sch (rowScheduleKernel (physicalRow D) sch)
    strictEarlyBranchOriginalTreeV1).comap Prod.fst measurable_fst
  (Kernel.id ×ₖ κ).map (strictEarlyBranchSiblingTerminalV1 D a p q r)

theorem strictEarlyBranchRawKernel_markovV1 (D : Trial) (a : ℝ) {p q r : Level}
    (hqr : q ≤ r) (hrp : r ≤ p) : IsMarkovKernel (strictEarlyBranchRawKernelV1 D a p q r) := by
  let R := physicalRow D
  let sch := strictEarlyBranchClockV1 p q r
  let K := rowRecordKernel R sch (rowScheduleKernel R sch) strictEarlyBranchOriginalTreeV1
  have hEdge := Subdivision.rowScheduleKernel_markov_admissible R
    (physicalSourceRow_admissible D) sch (strictEarlyBranchClock_antitoneV1 hqr hrp)
  let _ : IsMarkovKernel K := rowRecordKernel_markov R sch _ hEdge _
  let κ : Kernel (StrictEarlyBranchRetainedV1 D) (StrictEarlyBranchSiblingRecordV1 D) :=
    K.comap Prod.fst measurable_fst
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  exact Kernel.IsMarkovKernel.map (Kernel.id ×ₖ κ)
    (measurable_strictEarlyBranchSiblingTerminalV1 D a p q r)

theorem strictEarlyBranch_rawJointTerminalV1 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hq1 : q < 1) (hFuture : q < freeQuantile D w) (hLate : freeQuantile D w ≤ p)
    (a : ℝ) :
    let M := strictEarlyBranchMovesV1 A.val w
    let X := M.reservedSummand
    let G := X.history.original
    JointTerminalLaw (observedTreeLaw (physicalRow D) G (reservedSourcePath M) (reservedSourceMark M))
      (strictEarlyBranchRetainedReadV1 D)
      (fun z => (reservedReplacementPair q a X true .prefix true z).1)
      (strictEarlyBranchRawKernelV1 D a p q (freeQuantile D w)) := by
  intro M X G
  let r := freeQuantile D w
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let sch := strictEarlyBranchClockV1 p q r
  let J := strictEarlyBranchReferenceV1 A hw hq1 hFuture hLate
  let path := reservedSourcePath M
  let mark := reservedSourceMark M
  let T := strictEarlyBranchTreeV1
  let left : SpinAddress strictEarlyBranchFutureTreeV1 := .inl ⟨⟩
  let stem : RawSample D.N T → ObservedPrefixState D.N :=
    fun z => (z.1, fieldAlong R sch T (.inl left) 0 z.2)
  let retain : ObservedPrefixState D.N → StrictEarlyBranchRetainedV1 D :=
    fun z => ((z.1,z.2 q),z.2 r)
  let term := strictEarlyBranchSiblingTerminalV1 D a p q r
  let actual := fun z : ObservedTreeSample D.N X.arity 3 =>
    (reservedReplacementPair q a X true .prefix true z).1
  let observe := strictEarlyBranchRetainedReadV1 D (k := X.arity)
  let finite := fixedNativeFiniteRead R J id path mark
  have hq (t : Level) : Measurable (fun z : ObservedPrefixState D.N => z.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  have hRetain : Measurable retain := (measurable_fst.prodMk (hq q)).prodMk (hq r)
  have hTerm : Measurable term := measurable_strictEarlyBranchSiblingTerminalV1 D a p q r
  have hFinite : Measurable finite := measurable_fixedNativeFiniteRead R J id path mark
  have hObserve : Measurable observe :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 2).comp measurable_snd.snd)
  let payRead : ObservedTreeSample D.N X.arity 3 → RawFixedJointRecord D := fun z =>
    ((((z.1,z.2.2 0), z.2.2 1),z.2.2 0), (z.2.1 (X.original 2),z.2.1 (X.original 3)))
  have hPayRead : Measurable payRead :=
    (((measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 1).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply (X.original 2)).prodMk (measurable_pi_apply (X.original 3))).comp
        measurable_snd.fst)
  obtain ⟨_,_,_,_,hQ,hP,hRk,_,_,_⟩ := strictEarlyBranch_nativeGeometryV1 A hw hFuture
  change mark 0 = q at hQ
  change mark 1 = p at hP
  change mark 2 = r at hRk
  have hOrig : pairMeet G X.first = p := hP
  have hPayFormula : actual = rawFixedJointExterior D a q p ∘ payRead := by
    funext z
    simp [actual, payRead, reservedReplacementPair, physicalProtectedPart, protectedValue,
      reservedWholeSlot, physicalPairPart, rawFixedJointExterior, G, hOrig]
  have hActual : Measurable actual := hPayFormula ▸
    (measurable_rawFixedJointExterior D a q p).comp hPayRead
  have hRole (i : Fin 4 ⊕ Bool) :
      J.labels (strictEarlyBranchNativeRolesV1 M i) = strictEarlyBranchReferenceRolesV1 i := by
    let e := Equiv.ofBijective (strictEarlyBranchNativeRolesV1 M)
      (strictEarlyBranchRoles_bijectiveV1 A hw hq1 hFuture)
    change strictEarlyBranchReferenceRolesV1 (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have hPath₀ : J.labels (path 0) = .inr (.inr (.inl ⟨⟩)) := hRole (.inl 2)
  have hPath₁ : J.labels (path 1) = .inr (.inl (.inl ⟨⟩)) := by
    obtain ⟨hFirst,_⟩ := strictEarlyBranch_nativeGeometryV1 A hw hFuture
    have h : path 1 = X.original 0 := congrArg Prod.fst hFirst
    rw [h]
    exact hRole (.inl 0)
  have hPath₂ : J.labels (path 2) = .inl left := hRole (.inr false)
  have hSpin₃ : J.labels (X.original 3) = .inr (.inr (.inr ⟨⟩)) := hRole (.inl 3)
  have hData (z : RawSample D.N T) : observe (finite z) = retain (stem z) := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change fieldAlong R sch T (J.labels (path 0)) 0 z.2 (mark 0) =
        fieldAlong R sch T (.inl left) 0 z.2 q
      rw [hPath₀,hQ]
      simp only [T, strictEarlyBranchTreeV1, fieldAlong, sch, strictEarlyBranchClockV1, le_rfl, ite_true]
    · change fieldAlong R sch T (J.labels (path 2)) 0 z.2 (mark 2) =
        fieldAlong R sch T (.inl left) 0 z.2 r
      rw [hPath₂,hRk]
  have hVal (z : RawSample D.N T) : actual (finite z) = term (retain (stem z), z.2.2.2) := by
    rw [hPayFormula]
    change rawFixedJointExterior D a q p (payRead (finite z)) = _
    have fQ : (finite z).2.2 0 = (retain (stem z)).1.2 :=
      congrArg (fun x : StrictEarlyBranchRetainedV1 D => x.1.2) (hData z)
    have fP : (finite z).2.2 1 = fieldAlong R sch strictEarlyBranchOriginalTreeV1
        (.inl (.inl ⟨⟩)) (retain (stem z)).1.2 z.2.2.2 p := by
      change fieldAlong R sch T (J.labels (path 1)) 0 z.2 (mark 1) = _
      rw [hPath₁,hP]
      have hpq : ¬ p ≤ q := (hFuture.trans_le hLate).not_ge
      simp only [retain, stem, T, strictEarlyBranchTreeV1, fieldAlong, sch,
        strictEarlyBranchClockV1, hpq, ite_false, le_rfl, ite_true, Sum.elim_inr,
        observedSegment, min_self]
      rw [max_eq_right (show (0 : Level) ≤ q from q.property.1)]
    have s₂ : (finite z).2.1 (X.original 2) =
        spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inl ⟨⟩)) z.2.2.2 := by
      change spinAt (J.labels (path 0)) z.2 = _
      rw [hPath₀]
      rfl
    have s₃ : (finite z).2.1 (X.original 3) =
        spinAt (T := strictEarlyBranchOriginalTreeV1) (.inr (.inr ⟨⟩)) z.2.2.2 := by
      change spinAt (J.labels (X.original 3)) z.2 = _
      rw [hSpin₃]
      rfl
    change rawFixedJointExterior D a q p
      ((((z.1,(finite z).2.2 0),(finite z).2.2 1),(finite z).2.2 0),
        ((finite z).2.1 (X.original 2),(finite z).2.1 (X.original 3))) = _
    rw [fQ,fP,s₂,s₃]
    rfl
  have hJoint := nativeOffStemJointTerminalLaw_atForkV1 R hR sch rfl
    (strictEarlyBranchClock_antitoneV1 hFuture.le hLate) rfl
    strictEarlyBranchFutureTreeV1 strictEarlyBranchOriginalTreeV1 left
    retain hRetain Prod.fst measurable_fst (fun _ => rfl) term hTerm
  change JointTerminalLaw (rawLaw R sch T) (fun z => retain (stem z))
    (fun z => term (retain (stem z),z.2.2.2)) (strictEarlyBranchRawKernelV1 D a p q r) at hJoint
  rw [strictEarlyBranch_observedLaw_eq_referenceV1 A hw hq1 hFuture hLate path mark]
  unfold JointTerminalLaw at hJoint ⊢
  change ((rawLaw R sch T).map finite).map (fun z => (observe z, actual z)) =
    ((rawLaw R sch T).map finite).map observe ⊗ₘ strictEarlyBranchRawKernelV1 D a p q r
  rw [Measure.map_map (hObserve.prodMk hActual) hFinite, Measure.map_map hObserve hFinite]
  simp only [Function.comp_def, hData, hVal]
  exact hJoint

theorem strictEarlyBranch_selectedPayingJointV1 {D : Trial} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s))
    (hFuture : z.val.2 < freeQuantile D w) (hLate : freeQuantile D w ≤ z.val.1)
    {π : Measure (Level × Level)} {a : ℝ}
    (P : ReservedPairedNativePieceV3 D π a true paired (strictEarlyBranchKeyV1 (paired.strict z).val))
    (hy : (z.val,fun _ => w) ∈ P.native.occupied) :
    let y := (z.val,fun _ => w)
    let M := P.native.source y
    let G := M.reservedSummand.history.original
    JointTerminalLaw (rawLaw (physicalRow D) G.level G.tree)
      (strictEarlyBranchRetainedReadV1 D ∘ P.native.nativeRead y)
      (fun t => (P.native.test y (P.native.finiteRead y t)).2.1)
      (strictEarlyBranchRawKernelV1 D a z.val.1 z.val.2 (freeQuantile D w)) := by
  intro y M G
  let A := paired.strict z
  let X := M.reservedSummand
  let obs := strictEarlyBranchRetainedReadV1 D (k := X.arity)
  let pay := fun t : ObservedTreeSample D.N X.arity 3 =>
    (reservedReplacementPair z.val.2 a X true .prefix true t).1
  have hM : M = strictEarlyBranchMovesV1 A.val w :=
    Option.some.inj ((P.moves_eq y hy).symm.trans (strictEarlyBranch_pairedMovesV1 paired z w))
  have hModel := strictEarlyBranch_rawJointTerminalV1 A hw
    ((paired.ordered z z.property).2.1.trans (paired.ordered z z.property).2.2) hFuture hLate a
  have hCondition : JointTerminalLaw
    (observedTreeLaw (physicalRow D) G (reservedSourcePath M) (reservedSourceMark M)) obs pay
    (strictEarlyBranchRawKernelV1 D a z.val.1 z.val.2 (freeQuantile D w)) := by
    dsimp only [G,obs,pay,X]
    rw [hM]
    exact hModel
  have hNative : (rawLaw (physicalRow D) G.level G.tree).map (P.native.nativeRead y) =
      observedTreeLaw (physicalRow D) G (reservedSourcePath M) (reservedSourceMark M) := by
    unfold Marked.NativeSourcePieceV2.nativeRead observedTreeLaw
    simp only [← Function.comp_apply (f := P.native.draw y) (g := P.native.path),
      P.paths y hy, P.marks y hy]
    rfl
  have hNativeMeas : Measurable (P.native.nativeRead y) := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk ?_)
    exact Measurable.of_eval fun j =>
      (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels (P.native.draw y (P.native.path j)))
        (P.native.mark y j)).comp (measurable_const.prodMk measurable_snd)
  have hObs : Measurable obs :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)).prodMk
      ((measurable_pi_apply 2).comp measurable_snd.snd)
  have hPay : Measurable pay := (measurable_reservedReplacementPairV11 X z.val.2 a true true .prefix).fst
  have hPayEq (t : RawSample D.N G.tree) :
      (P.native.test y (P.native.finiteRead y t)).2.1 = pay (P.native.nativeRead y t) :=
    congrArg Prod.fst (P.tests y hy (P.native.nativeRead y t))
  unfold JointTerminalLaw at hCondition ⊢
  simp only [hPayEq]
  change (rawLaw (physicalRow D) G.level G.tree).map
    ((fun t => (obs t,pay t)) ∘ P.native.nativeRead y) =
    (rawLaw (physicalRow D) G.level G.tree).map (obs ∘ P.native.nativeRead y) ⊗ₘ _
  rw [← Measure.map_map (hObs.prodMk hPay) hNativeMeas, ← Measure.map_map hObs hNativeMeas, hNative]
  exact hCondition

theorem strictEarlyBranch_selectedOutsideV1 {D : Trial} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (z : exterior) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s)) (hFuture : z.val.2 < freeQuantile D w)
    {π : Measure (Level × Level)} {a : ℝ}
    (P : ReservedPairedNativePieceV3 D π a true paired (strictEarlyBranchKeyV1 (paired.strict z).val))
    (hy : (z.val,fun _ => w) ∈ P.native.occupied) :
    let y := (z.val,fun _ => w)
    let r := freeQuantile D w
    ∀ t, (P.native.test y (P.native.finiteRead y t)).2.2 =
      let obs := strictEarlyBranchRetainedReadV1 D (P.native.nativeRead y t)
      enteringSelf D r obs.1.1 obs.2 - expectedSelfOverlap D r := by
  intro y r t
  let M := P.native.source y
  let X := M.reservedSummand
  let A := paired.strict z
  have hM : M = strictEarlyBranchMovesV1 A.val w :=
    Option.some.inj ((P.moves_eq y hy).symm.trans (strictEarlyBranch_pairedMovesV1 paired z w))
  have hRank : pairMeet X.history.original X.second = r := by
    dsimp only [X]
    rw [hM]
    exact (strictEarlyBranch_nativeGeometryV1 A hw hFuture).2.1
  rw [show (P.native.test y (P.native.finiteRead y t)).2.2 =
    (reservedReplacementPair z.val.2 a X true .prefix true (P.native.nativeRead y t)).2
    from congrArg Prod.snd (P.tests y hy (P.native.nativeRead y t))]
  change enteringSelf D (pairMeet X.history.original X.second) (P.native.nativeRead y t).1
    ((P.native.nativeRead y t).2.2 2) - expectedSelfOverlap D (pairMeet X.history.original X.second) = _
  rw [hRank]
  rfl

end SKUpper.Route
