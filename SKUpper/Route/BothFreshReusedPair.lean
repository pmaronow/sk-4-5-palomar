module
public import SKUpper.Route.BothFreshFingerprint
public import SKUpper.Route.PreservedMeetOrigin
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
public import SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
public import SKUpper.Marked.ScheduledRecords
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
public import SKUpper.Assemblies.III.ReservedPrivateForkPriceV6
import all SKUpper.Native.PhysicalSummandForkMarginals
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Route.BothFreshFingerprint
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

@[expose] public section
noncomputable section

set_option maxHeartbeats 1500000

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped ENNReal ProbabilityTheory Classical

namespace SKUpper.Route
open RouteSingleForkPhysicalState Marked

open private forkMark_singleton forkSkeleton_shape
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private keptLevel locatedLevel distinctTerminalContacts sameTerminalContact meetsOnSeed
  pairMeet_keep pairMeet_terminal terminalMeet_self testedVertex_of_unique
  from SKUpper.Route.BothFreshFingerprint
open private appendLabel appendLabel_surjective oldExit_contacts terminalMeet
  from SKUpper.MarkedAdapters.RoundedRankLawV4
open private twoFresh_vertexMeet vertexAddress vertexMeet_swap
  from SKUpper.MarkedAdapters.RoundedRankGeometryV4

def bothFreshReusedFirst {D : Trial} (A : ConnectedAppends D 2) (w : ℝ) : A.FirstChoice :=
  .same (.inr (A.base.skeleton.terminal 0,w))

def bothFreshReusedSecond {D : Trial} (A : ConnectedAppends D 2) (w : ℝ) :
    A.SecondChoice (bothFreshReusedFirst A w) :=
  let U := (bothFreshReusedFirst A w).apply A.first
  .oldPair U.first U.second U.distinct

private def cellLabels : Fin 4 ≃ Fin 2 ⊕ Bool where
  toFun := ![.inl 0,.inl 1,.inr false,.inr true]
  invFun
    | .inl i => if i = 0 then 0 else 1
    | .inr false => 2
    | .inr true => 3
  left_inv := by decide
  right_inv x := by
    rcases x with i | b
    · fin_cases i <;> rfl
    · cases b <;> rfl

private theorem freshLabel_bijective {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    {site : Fin (U.after.vertices+1)} (f : FreshExit U site U.first) (g : FreshExit U site U.second) :
    Function.Bijective (appendLabel U) := by
  refine ⟨?_, appendLabel_surjective U⟩
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (U.keep.spin_injective h)
  · cases j
    · exact (f.1 i h).elim
    · exact (g.1 i h).elim
  · cases i
    · exact (f.1 j h.symm).elim
    · exact (g.1 j h.symm).elim
  · cases i <;> cases j
    · rfl
    · exact (U.distinct h).elim
    · exact (U.distinct h.symm).elim
    · rfl

private theorem oldPair_keep_surjective {k : ℕ} {H : HistoryTree k} (V : AddressedAppend H)
    {i j : Fin k} (hi : V.first = V.keep.spin i) (hj : V.second = V.keep.spin j) :
    Function.Surjective V.keep.spin := by
  intro x
  rcases V.exhaustive x with old | hx | hx
  · exact old
  · exact ⟨i, hi.symm.trans hx.symm⟩
  · exact ⟨j, hj.symm.trans hx.symm⟩

private def threeLeftMeet (q z : Level) (i j : Fin 4) : Level :=
  if i = j then 1 else if i = 1 ∨ j = 1 then q else z

theorem bothFreshReused_fingerprint (D : Trial) (q : Level) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s))
    (hq : 0 < q) (hqz : q < freeQuantile D w) (hz : freeQuantile D w < 1) :
    let A := (singleForkRealizedAppendsV4 q choices realized).val
    let u := bothFreshReusedFirst A w
    let v := bothFreshReusedSecond A w
    let U := u.apply A.first
    let X := A.summand u v
    ∃ e : Fin 4 ≃ Fin X.arity,
      e 0 = X.original 0 ∧ e 1 = X.original 1 ∧
      (e 2,e 3) = X.first ∧ X.first = X.second ∧ X.first.1 ≠ X.first.2 ∧
      (∀ i j, pairMeet X.history.original (e i,e j) =
        if i = j then 1 else if i = 1 ∨ j = 1 then q else freeQuantile D w) ∧
      X.history.testedOrigin X.first = .drawn 1 w ∧
      u.coefficient D A.base.skeleton = cdf D (freeQuantile D w) ∧
      v.coefficient D U.after.skeleton = 1 ∧ u.creationRanks = [w] ∧ v.creationRanks = [] := by
  intro A u v U X
  let V := v.apply (A.second u)
  let H := A.base
  let z := freeQuantile D w
  let a : TreeAddress H.vertices := (H.skeleton.terminal 0,z)
  let b : AddressChoice H.vertices := .inr (H.skeleton.terminal 0,w)
  have seed := (singleForkRealizedAppendsV4 q choices realized).property
  change IsSingleForkOriginal q H.original ∧ NamedOriginalFork H 0 [.advance] ∧ H.nextMark = 1 at seed
  obtain ⟨fork, marksH, point⟩ := forkMark_singleton seed.2.1 seed.2.2
  obtain ⟨forkLevel, _, distinct, parent, vertices⟩ :=
    forkSkeleton_shape sameOriginalTerminal_of_contraction hq (hqz.trans hz) H seed.1 fork point
  have seedLevels (i : Fin (H.vertices+1)) :
      H.skeleton.level i = 0 ∨ H.skeleton.level i = q ∨ H.skeleton.level i = 1 := by
    rcases vertices i with rfl | rfl | ⟨j,rfl⟩
    · exact Or.inl H.skeleton.rootLevel
    · exact Or.inr (Or.inl forkLevel)
    · exact Or.inr (Or.inr (H.skeleton.ends j))
  have alegal : legalAddress H.skeleton a :=
    Or.inr ⟨by simpa [a, parent, forkLevel] using hqz, by simpa [a, H.skeleton.ends] using hz⟩
  have blegal : legalChoice D H.skeleton b := ⟨hw,alegal⟩
  have geo : ∃ site : Fin (U.after.vertices+1),
      Located U a site ∧ FreshExit U site U.first ∧ FreshExit U site U.second ∧
      DistinctExitFields U site site ∧
      OnlyAppendVertices U [a] [U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second] ∧
      AppendMarks U [⟨H.nextMark,some w,site⟩] :=
    A.firstGeometry.2.2.2.1 b blegal
  obtain ⟨site, hsite, f, g, distinctExit, only, marksU⟩ := geo
  have siteLevel := locatedLevel U alegal hsite
  change U.after.skeleton.level site = z at siteLevel
  obtain ⟨vfirst, vsecond, _, marksV⟩ :=
    (A.secondGeometry u).1 U.first U.second U.distinct
  change V.first = V.keep.spin U.first at vfirst
  change V.second = V.keep.spin U.second at vsecond
  let labelsU := cellLabels.trans (Equiv.ofBijective (appendLabel U) (freshLabel_bijective U f g))
  let keep := Equiv.ofBijective V.keep.spin ⟨V.keep.spin_injective, oldPair_keep_surjective V vfirst vsecond⟩
  let e := labelsU.trans keep
  have he₀ : e 0 = X.original 0 := rfl
  have he₁ : e 1 = X.original 1 := rfl
  have hePair : (e 2,e 3) = X.first := rfl
  have same : X.first = X.second := Prod.ext vfirst.symm vsecond.symm
  have qOld := meetsOnSeed H q seed.1
  have hne : H.skeleton.terminal 0 ≠ H.skeleton.terminal 1 := by
    intro h
    have he : addressMeet H.skeleton (H.skeleton.terminal 0,1) (H.skeleton.terminal 1,1) = 1 := by
      simp [addressMeet, h]
    exact (hqz.trans hz).ne (qOld.1.symm.trans he)
  have old₀ : addressMeet H.skeleton (H.skeleton.terminal 0,1) a = z ∧
      addressMeet H.skeleton a (H.skeleton.terminal 0,1) = z :=
    ⟨(sameTerminalContact H.skeleton 0 z).2, (sameTerminalContact H.skeleton 0 z).1⟩
  have old₁ : addressMeet H.skeleton (H.skeleton.terminal 1,1) a = q ∧
      addressMeet H.skeleton a (H.skeleton.terminal 1,1) = q :=
    ⟨(distinctTerminalContacts H.skeleton hne.symm 1 z).trans qOld.2,
      (distinctTerminalContacts H.skeleton hne z 1).trans qOld.1⟩
  have contacts₁ := oldExit_contacts U alegal hsite f
  have contacts₂ := oldExit_contacts U alegal hsite g
  have hh : terminalMeet U.after U.first U.second = z := by
    unfold terminalMeet
    rw [twoFresh_vertexMeet U f g distinctExit]
    change addressMeet U.after.skeleton (site,U.after.skeleton.level site)
      (site,U.after.skeleton.level site) = z
    simp [addressMeet, siteLevel]
  have hh' : terminalMeet U.after U.second U.first = z := by
    unfold terminalMeet
    rw [vertexMeet_swap]
    exact hh
  have matrixU (i j : Fin 4) :
      pairMeet U.after.original (labelsU i, labelsU j) = threeLeftMeet q z i j := by
    have fromSeed (i j : Fin 2) : pairMeet U.after.original (U.keep.spin i,U.keep.spin j) =
        addressMeet H.skeleton (H.skeleton.terminal i,1) (H.skeleton.terminal j,1) := by
      rw [pairMeet_keep]
      exact (sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j)
    fin_cases i <;> fin_cases j
    · exact (pairMeet_terminal _ _ _).trans (terminalMeet_self _ _)
    · exact (fromSeed 0 1).trans qOld.1
    · exact (pairMeet_terminal _ _ _).trans ((contacts₁ 0).1.trans old₀.1)
    · exact (pairMeet_terminal _ _ _).trans ((contacts₂ 0).1.trans old₀.1)
    · exact (fromSeed 1 0).trans qOld.2
    · exact (pairMeet_terminal _ _ _).trans (terminalMeet_self _ _)
    · exact (pairMeet_terminal _ _ _).trans ((contacts₁ 1).1.trans old₁.1)
    · exact (pairMeet_terminal _ _ _).trans ((contacts₂ 1).1.trans old₁.1)
    · exact (pairMeet_terminal _ _ _).trans ((contacts₁ 0).2.trans old₀.2)
    · exact (pairMeet_terminal _ _ _).trans ((contacts₁ 1).2.trans old₁.2)
    · exact (pairMeet_terminal _ _ _).trans (terminalMeet_self _ _)
    · exact (pairMeet_terminal _ _ _).trans hh
    · exact (pairMeet_terminal _ _ _).trans ((contacts₂ 0).2.trans old₀.2)
    · exact (pairMeet_terminal _ _ _).trans ((contacts₂ 1).2.trans old₁.2)
    · exact (pairMeet_terminal _ _ _).trans hh'
    · exact (pairMeet_terminal _ _ _).trans (terminalMeet_self _ _)
  have unique (j : Fin (U.after.vertices+1)) (hj : U.after.skeleton.level j = z) : j = site := by
    rcases only j with ⟨i,rfl⟩ | ⟨c,hc,place⟩ | terminal
    · rw [keptLevel] at hj
      rcases seedLevels i with h | h | h
      · exact ((hq.trans hqz).ne' (hj.symm.trans h)).elim
      · exact (hqz.ne' (hj.symm.trans h)).elim
      · exact (hz.ne (hj.symm.trans h)).elim
    · have he : c = a := by simpa using hc
      subst c
      exact congrArg Prod.fst (place.symm.trans hsite)
    · have he : j = U.after.skeleton.terminal U.first ∨ j = U.after.skeleton.terminal U.second := by
        simpa using terminal
      rcases he with rfl | rfl
      · exact (hz.ne (hj.symm.trans (U.after.skeleton.ends _))).elim
      · exact (hz.ne (hj.symm.trans (U.after.skeleton.ends _))).elim
  have tested : U.after.testedVertex (U.first,U.second) = site :=
    testedVertex_of_unique U.after _ _ _ z ((pairMeet_terminal _ _ _).trans hh) unique
  have oldLevel : U.after.skeleton.level (U.keep.vertex fork) = q := by rw [keptLevel, forkLevel]
  have forkNe : U.keep.vertex fork ≠ site :=
    fun he => hqz.ne (oldLevel.symm.trans ((congrArg U.after.skeleton.level he).trans siteLevel))
  have stored : U.after.marks = [⟨0,none,U.keep.vertex fork⟩, ⟨1,some w,site⟩] := by
    rw [marksU.2, marksH, seed.2.2]
    rfl
  let mark : HistoryMark U.after.vertices := ⟨1,some w,site⟩
  have member : mark ∈ U.after.marks := by rw [stored]; simp [mark]
  have originU : U.after.testedOrigin (U.first,U.second) = .drawn 1 w := by
    simp [HistoryTree.testedOrigin, tested, stored, List.find?, forkNe]
  have carried := append_preservesMarkedMeet V marksV U.first U.second mark member tested.symm
  have origin : X.history.testedOrigin X.first = .drawn 1 w := carried.2.2.1.trans originU
  have coeff₁ : u.coefficient D A.base.skeleton = cdf D z := by
    change cdf D z * (if legalChoice D H.skeleton b then (1 : ℝ) else 0) = _
    rw [ite_eq_left blegal, mul_one]
  refine ⟨e, he₀, he₁, hePair, same, ?_, ?_, origin, coeff₁, rfl, rfl, rfl⟩
  · exact fun h => U.distinct (V.keep.spin_injective h)
  · intro i j
    change pairMeet V.after.original (V.keep.spin (labelsU i),V.keep.spin (labelsU j)) = threeLeftMeet q z i j
    rw [pairMeet_keep]
    exact matrixU i j

theorem physicalSourceMoment_eq_reusedReplicaSquare {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (dom : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (i j : Fin k)
    (same : X.first = X.second) (distinct : X.first.1 ≠ X.first.2) :
    physicalSourceMoment D X i j (fun _ => 1) =
      replicaDefectSquare D (pairMeet X.history.original X.first) := by
  let G := X.history.original
  let z := pairMeet G X.first
  let pair := fun σ : Fin X.arity → Configuration D.N => (σ X.first.1,σ X.first.2)
  have hp : Measurable pair := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hMarg := physicalSourceTreePairV3_of_rowSemigroup normalizedRowLawsV3.1 rowSemigroupV3
    D K tag dom X.arity G X.first.1 X.first.2 distinct
  have hFork : physicalSourceForkPair D z = (replicaLaw D z).map Prod.snd := by
    obtain ⟨hState, hArm⟩ :=
      physicalSourceNativeForkV3_of_edge physicalSourceNativeEdgeV3 D K tag dom z
    rw [physicalSourceForkPair, hState, replicaLaw_pair_eq_nativeFork]
    simp_rw [hArm]
  rw [physicalSourceMoment_eq_spinIntegral]
  simp only [one_mul, ← same, ← pow_two]
  change (∫ σ, RouteSingleForkPhysicalState.defect D z (pair σ) ^ 2 ∂physicalSpinsLaw D G) = _
  rw [← integral_map hp.aemeasurable
    (measurable_of_finite (fun p : SpinPair D.N => RouteSingleForkPhysicalState.defect D z p ^ 2)).aestronglyMeasurable]
  change (physicalSpinsLaw D G).map pair = physicalSourceForkPair D z at hMarg
  rw [hMarg, hFork]
  rfl

open FiniteTerminalGenealogy PrivateForkGeometry
open private rawLaw_map_spins rowSpinKernel_advance_fixed rootEntranceLaw_probability
  rowEndpoint_markov abs_integral_le_one integrable_of_unit_bound
  from SKUpper.Assemblies.III.RouteSingleForkScalarProduct

private def leftLeaves : FiniteTerminalGenealogy 1 :=
  .fork (.advance .leaf) (.fork (.advance .leaf) (.advance .leaf))
private def reuseScalarTree : FiniteTerminalGenealogy 3 :=
  .advance (.fork (.advance leftLeaves) (.advance (.advance .leaf)))

private def reuseScalarLevels (q z : Level) : ℕ → Level
  | 0 => 1
  | 1 => z
  | 2 => q
  | _ => 0

private theorem reuseScalarLevels_antitone {q z : Level} (h : q ≤ z) :
    Antitone (reuseScalarLevels q z) := by
  apply antitone_nat_of_succ_le
  intro i
  match i with
  | 0 => exact z.property.2
  | 1 => exact h
  | 2 => exact q.property.1
  | i+3 => exact le_rfl

private def reuseScalarLabels : Fin 4 ≃ SpinAddress reuseScalarTree where
  toFun := ![.inl (.inl ()), .inr (), .inl (.inr (.inl ())), .inl (.inr (.inr ()))]
  invFun
    | .inl (.inl ()) => 0
    | .inr () => 1
    | .inl (.inr (.inl ())) => 2
    | .inl (.inr (.inr ())) => 3
  left_inv := by decide
  right_inv x := by rcases x with ((⟨⟩ | (⟨⟩ | ⟨⟩)) | ⟨⟩) <;> rfl

private theorem reuseScalar_meets (q z : Level) (i j : Fin 4) :
    meetLevel (reuseScalarLevels q z) (reuseScalarLabels i) (reuseScalarLabels j) =
      threeLeftMeet q z i j := by
  fin_cases i <;> fin_cases j <;> rfl

private abbrev Triple (m : ℕ) := Configuration m × (Configuration m × Configuration m)

private def tripleFrom {m : ℕ} (R : CascadeRow m) (z : Level) :
    Kernel (RowEntrance m) (Triple m) :=
  let arm := rowTerminalFromV3 R z
  arm ×ₖ (arm ×ₖ arm)

private theorem tripleFrom_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (z : Level) : IsMarkovKernel (tripleFrom R z) := by
  let := rowTerminalFromV3_markov R hR z
  unfold tripleFrom
  infer_instance

private theorem reuseScalar_spinLaw {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q z : Level) (hqz : q ≤ z) :
    (rawLaw R (reuseScalarLevels q z) reuseScalarTree).map (fun y => spins reuseScalarTree y.2) =
      ((tripleFrom R z ∘ₖ rowFieldEndpointV3 R q z) ×ₖ
        (rowTerminalFromV3 R z ∘ₖ rowFieldEndpointV3 R q z)) ∘ₘ
          (rowFieldEndpointV3 R 0 q ∘ₘ rootEntranceLaw R) := by
  let levels := reuseScalarLevels q z
  have hlevels := reuseScalarLevels_antitone hqz
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR levels hlevels
  rw [rawLaw_map_spins R hR levels hlevels]
  simp only [reuseScalarTree, leftLeaves, rowSpinKernel_advance_fixed R hR levels hlevels,
    rowSpinKernel_fork R levels _ he, rowSpinKernel_leaf]
  let E := rowFieldEndpointV3 R
  let K := (tripleFrom R z ∘ₖ E q z) ×ₖ (rowTerminalFromV3 R z ∘ₖ E q z)
  change (K ∘ₖ E 0 q) ∘ₘ rootEntranceLaw R = K ∘ₘ (E 0 q ∘ₘ rootEntranceLaw R)
  exact Measure.comp_assoc.symm

private def reusedLeftTest (B : Finset (Fin 3)) (s : Triple 1) : ℝ :=
  let p := scalarSign s.2.1 * scalarSign s.2.2
  (if 0 ∈ B then scalarSign s.1 else 1) *
    (if 1 ∈ B then p else 1) * (if 2 ∈ B then p else 1)

private def reusedRightTest (B : Finset (Fin 3)) (s : Configuration 1) : ℝ :=
  if 0 ∈ B then scalarSign s else 1

private theorem reusedLeftTest_bound (B : Finset (Fin 3)) (s : Triple 1) :
    |reusedLeftTest B s| ≤ 1 := by
  by_cases h₀ : 0 ∈ B <;> by_cases h₁ : 1 ∈ B <;> by_cases h₂ : 2 ∈ B <;>
    simp [reusedLeftTest, scalarSign, abs_mul, Paper.abs_spinSign, h₀, h₁, h₂]

private theorem reusedRightTest_bound (B : Finset (Fin 3)) (s : Configuration 1) :
    |reusedRightTest B s| ≤ 1 := by
  by_cases h : 0 ∈ B <;> simp [reusedRightTest, scalarSign, Paper.abs_spinSign, h]

private def reusedScalarBlock (D : Trial) (B : Finset (Fin 3)) (q z : Level) : ℝ :=
  ∫ x : Marked.RawSample 1 reuseScalarTree,
    let s := spins reuseScalarTree x.2
    reusedLeftTest B s.1 * reusedRightTest B s.2
    ∂rawLaw (responseScalarRow D)
      (reuseScalarLevels (varianceMap D q) (varianceMap D z)) reuseScalarTree

private theorem reusedScalarBlock_measurable (D : Trial) (S : PrivateForkScalarRowOnV6 D)
    (B : Finset (Fin 3)) : Measurable (fun p : Level × Level => reusedScalarBlock D B p.1 p.2) := by
  let Q := fun p : Level × Level => reuseScalarLevels (varianceMap D p.1) (varianceMap D p.2)
  have hQ (i : ℕ) : Measurable (fun p => Q p i) := by
    match i with
    | 0 => exact measurable_const
    | 1 => exact S.monotone.measurable.comp measurable_snd
    | 2 => exact S.monotone.measurable.comp measurable_fst
    | i+3 => exact measurable_const
  exact scheduledRecordIntegral (responseScalarRow D) S.admissible Q hQ reuseScalarTree
    ((measurable_of_finite (fun s : Triple 1 × Configuration 1 =>
      reusedLeftTest B s.1 * reusedRightTest B s.2)).comp ((measurable_spins reuseScalarTree).comp measurable_snd))

private def blockPairs : Fin 3 → Fin 4 × Fin 4
  | 0 => (0,1)
  | _ => (2,3)

private def readFour (s : Triple 1 × Configuration 1) : Fin 4 → Configuration 1 :=
  ![s.1.1,s.2,s.1.2.1,s.1.2.2]

private theorem terminalProduct_eq (B : Finset (Fin 3)) (s : Triple 1 × Configuration 1) :
    (∏ b ∈ B, scalarSign (readFour s (blockPairs b).1) * scalarSign (readFour s (blockPairs b).2)) =
      reusedLeftTest B s.1 * reusedRightTest B s.2 := by
  let f := fun b : Fin 3 => scalarSign (readFour s (blockPairs b).1) * scalarSign (readFour s (blockPairs b).2)
  change (∏ b ∈ B, f b) = _
  have he : (Finset.univ.filter fun b : Fin 3 => b ∈ B) = B := by ext b; simp
  rw [← he, Finset.prod_filter, Fin.prod_univ_three, he]
  by_cases h₀ : 0 ∈ B <;> by_cases h₁ : 1 ∈ B <;> by_cases h₂ : 2 ∈ B <;>
    simp [f, blockPairs, readFour, reusedLeftTest, reusedRightTest, h₀, h₁, h₂] <;> ring

private theorem reusedScalarBlock_eq_actual (D : Trial) (S : PrivateForkScalarRowOnV6 D)
    {H : HistoryTree 2} (X : ConnectedSummand H) (B : Finset (Fin 3))
    (q z : Level) (hqz : q ≤ z)
    (e : Fin 4 ≃ Fin X.arity) (left : e 0 = X.original 0) (right : e 1 = X.original 1)
    (fresh : (e 2,e 3) = X.first) (same : X.first = X.second)
    (meets : ∀ i j, pairMeet X.history.original (e i,e j) = threeLeftMeet q z i j) :
    scalarPairMoment D X 0 1 B = reusedScalarBlock D B q z := by
  let G := X.history.original
  let R := responseScalarRow D
  let sch := reuseScalarLevels (varianceMap D q) (varianceMap D z)
  let P : OriginalTree 4 := ⟨3, reuseScalarTree, sch,
    ⟨reuseScalarLevels_antitone (S.monotone hqz), rfl,rfl⟩, reuseScalarLabels⟩
  let G' : OriginalTree 4 := { G with labels := e.trans G.labels }
  let G'' : OriginalTree 4 := { G' with
    level := varianceMap D ∘ G'.level
    schedule := ⟨S.monotone.comp_antitone G'.schedule.1,
      by rw [Function.comp_apply, G'.schedule.2.1, S.one],
      by rw [Function.comp_apply, G'.schedule.2.2, S.zero]⟩ }
  have hm (i j : Fin 4) : meetLevel G''.level (G''.labels i) (G''.labels j) =
      meetLevel P.level (P.labels i) (P.labels j) := by
    have hs : sch = varianceMap D ∘ reuseScalarLevels q z := by
      funext d
      match d with
      | 0 => exact S.one.symm
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => exact S.zero.symm
    change varianceMap D (pairMeet G (e i,e j)) =
      meetLevel sch (reuseScalarLabels i) (reuseScalarLabels j)
    rw [hs]
    change varianceMap D (pairMeet G (e i,e j)) =
      varianceMap D (meetLevel (reuseScalarLevels q z) (reuseScalarLabels i) (reuseScalarLabels j))
    rw [meets, reuseScalar_meets]
  have native := rawSpinLaw_eq_of_sameMeetsV3 R S.admissible G'' P hm
  let get (T : OriginalTree 4) := fun y : Marked.RawSample 1 T.tree =>
    fun i => spinAt (E := VectorBrownianSample 1) (T.labels i) y.2
  have mget (T : OriginalTree 4) : Measurable (get T) := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin T.tree (T.labels i)).comp measurable_snd
  let F := fun σ : Fin 4 → Configuration 1 => ∏ b ∈ B,
    scalarSign (σ (blockPairs b).1) * scalarSign (σ (blockPairs b).2)
  have hF : Measurable F := measurable_of_finite F
  have hL (b : Fin 3) : (e (blockPairs b).1,e (blockPairs b).2) = X.pair 0 1 b := by
    fin_cases b
    · exact Prod.ext left right
    · exact fresh
    · exact fresh.trans same
  have leftInt :
      scalarPairMoment D X 0 1 B =
        ∫ y, F (get G'' y) ∂rawLaw R G''.level G''.tree := by
    unfold scalarPairMoment
    apply integral_congr_ae
    filter_upwards [] with y
    unfold F
    apply Finset.prod_congr rfl
    intro b _
    have h₁ : e (blockPairs b).1 = (X.pair 0 1 b).1 := congrArg Prod.fst (hL b)
    have h₂ : e (blockPairs b).2 = (X.pair 0 1 b).2 := congrArg Prod.snd (hL b)
    change scalarSign (spinAt (G.labels (X.pair 0 1 b).1) y.2) *
        scalarSign (spinAt (G.labels (X.pair 0 1 b).2) y.2) =
      scalarSign (spinAt (G.labels (e (blockPairs b).1)) y.2) *
        scalarSign (spinAt (G.labels (e (blockPairs b).2)) y.2)
    rw [h₁, h₂]
  have rightInt :
      (∫ y, F (get P y) ∂rawLaw R P.level P.tree) = reusedScalarBlock D B q z := by
    apply integral_congr_ae
    filter_upwards [] with y
    have he : get P y = readFour (spins reuseScalarTree y.2) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact terminalProduct_eq B _
  rw [leftInt, ← rightInt, ← integral_map (mget G'').aemeasurable hF.aestronglyMeasurable,
    ← integral_map (mget P).aemeasurable hF.aestronglyMeasurable]
  congr 1

private theorem reusedScalarBlock_variation (D : Trial) (S : PrivateForkScalarRowOnV6 D)
    (B : Finset (Fin 3)) (z : Level) :
    (∀ q ∈ Ioo (0 : Level) z, |reusedScalarBlock D B q z| ≤ 1) ∧
      eVariationOn (fun q => reusedScalarBlock D B q z) (Ioo (0 : Level) z) ≤ 6 := by
  let R := responseScalarRow D
  let E := scalarAdvance D
  let μ := fun q => E 0 q ∘ₘ rootEntranceLaw R
  let L := tripleFrom R (varianceMap D z)
  let M := rowTerminalFromV3 R (varianceMap D z)
  let f := fun q x => ∫ s, reusedLeftTest B s ∂(L ∘ₖ E q z) x
  let g := fun q x => ∫ s, reusedRightTest B s ∂(M ∘ₖ E q z) x
  let cell := Ioo (0 : Level) z
  let := rootEntranceLaw_probability R S.admissible
  let _ : IsMarkovKernel L := tripleFrom_markov R S.admissible _
  let _ : IsMarkovKernel M := rowTerminalFromV3_markov R S.admissible _
  have advanceMarkov {a b : Level} (hab : a ≤ b) : IsMarkovKernel (E a b) :=
    rowEndpoint_markov R S.admissible (S.monotone hab)
  have hμ (q : Level) : IsProbabilityMeasure (μ q) := by
    let := advanceMarkov (show (0 : Level) ≤ q from q.property.1)
    dsimp only [μ]
    infer_instance
  have fMeas : ∀ q ∈ cell, Measurable (f q) := fun _ _ =>
    (measurable_of_finite (reusedLeftTest B)).stronglyMeasurable.integral_kernel.measurable
  have gMeas : ∀ q ∈ cell, Measurable (g q) := fun _ _ =>
    (measurable_of_finite (reusedRightTest B)).stronglyMeasurable.integral_kernel.measurable
  have fBound : ∀ q ∈ cell, ∀ x, |f q x| ≤ 1 := by
    intro q hq x
    let := advanceMarkov hq.2.le
    exact abs_integral_le_one (measurable_of_finite _) (reusedLeftTest_bound B)
  have gBound : ∀ q ∈ cell, ∀ x, |g q x| ≤ 1 := by
    intro q hq x
    let := advanceMarkov hq.2.le
    exact abs_integral_le_one (measurable_of_finite _) (reusedRightTest_bound B)
  have squareCap {F : Level → RowEntrance 1 → ℝ}
      (hMeas : ∀ q ∈ cell, Measurable (F q)) (hBound : ∀ q ∈ cell, ∀ x, |F q x| ≤ 1)
      (q : Level) (hq : q ∈ cell) : (∫ x, F q x ^ 2 ∂μ q) ≤ 1 := by
    let := hμ q
    have hb (x : RowEntrance 1) : |F q x ^ 2| ≤ 1 := by
      rw [abs_pow, ← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound q hq x) 2
    have hi := integrable_of_unit_bound (μ := μ q) ((hMeas q hq).pow_const 2) hb
    simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun x => (le_abs_self _).trans (hb x))
  have compose {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) : E b c ∘ₖ E a b = E a c :=
    rowFieldEndpointV3_comp R S.admissible _ _ _ (S.monotone hab) (S.monotone hbc)
  have advanceMean {Y : Type} [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
      (tail : Kernel (RowEntrance 1) Y) [IsMarkovKernel tail] (test : Y → ℝ)
      {a b : Level} (hab : a ≤ b) (hbz : b ≤ z) (x : RowEntrance 1) :
      (∫ y, test y ∂(tail ∘ₖ E a z) x) = ∫ v, (∫ y, test y ∂(tail ∘ₖ E b z) v) ∂E a b x := by
    let := advanceMarkov hab
    let := advanceMarkov hbz
    rw [← compose hab hbz, ← Kernel.comp_assoc]
    exact Kernel.integral_comp Integrable.of_finite
  have eqBlock (q : Level) (hq : q ∈ cell) :
      reusedScalarBlock D B q z = ∫ x, f q x * g q x ∂μ q := by
    let F := fun y : Triple 1 × Configuration 1 => reusedLeftTest B y.1 * reusedRightTest B y.2
    have hRead : Measurable (fun y : Marked.RawSample 1 reuseScalarTree => spins reuseScalarTree y.2) :=
      (measurable_spins reuseScalarTree).comp measurable_snd
    let := advanceMarkov hq.2.le
    let := hμ q
    let raw := rawLaw R (reuseScalarLevels (varianceMap D q) (varianceMap D z)) reuseScalarTree
    change (∫ y : Marked.RawSample 1 reuseScalarTree, F (spins reuseScalarTree y.2) ∂raw) = _
    have hzero : rowFieldEndpointV3 R 0 (varianceMap D q) = E 0 q := by
      change _ = rowFieldEndpointV3 R (varianceMap D 0) (varianceMap D q)
      rw [S.zero]
    have law : raw.map (fun y => spins reuseScalarTree y.2) =
        ((L ∘ₖ E q z) ×ₖ (M ∘ₖ E q z)) ∘ₘ μ q := by
      have h := reuseScalar_spinLaw R S.admissible _ _ (S.monotone hq.2.le)
      rw [hzero] at h
      exact h
    rw [← integral_map hRead.aemeasurable (measurable_of_finite F).aestronglyMeasurable, law]
    change (∫ y : Triple 1 × Configuration 1, F y ∂(((L ∘ₖ E q z) ×ₖ (M ∘ₖ E q z)) ∘ₘ μ q)) = _
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite]
    simp only [Kernel.const_apply, Kernel.prod_apply]
    exact integral_congr_ae (.of_forall fun x => integral_prod_mul (reusedLeftTest B) (reusedRightTest B))
  obtain ⟨ha,hv⟩ := singleForkPhysicalVariation_of_twoTime cell μ f g
    (fun q => reusedScalarBlock D B q z) (Bf := 1) (Bg := 1) (D₁ := 1) (D₂ := 1)
    (fun q _ => let := hμ q; inferInstance) fMeas gMeas fBound gBound eqBlock
    (squareCap fMeas fBound) (squareCap gMeas gBound) (by
      intro a _ b hb hab
      refine ⟨E a b, advanceMarkov hab, ?_, ?_, ?_⟩
      · dsimp only [μ]
        rw [Measure.comp_assoc, compose a.property.1 hab]
      · exact .of_forall (advanceMean L (reusedLeftTest B) hab hb.2.le)
      · exact .of_forall (advanceMean M (reusedRightTest B) hab hb.2.le))
  refine ⟨by simpa only [Real.sqrt_one, mul_one] using ha, ?_⟩
  exact hv.trans (by norm_num)

private def reusedScalarWeight (D : Trial) (q z : Level) : ℝ :=
  let m := fun B => reusedScalarBlock D B q z
  m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} - m {2} * m {0,1} +
    2 * m {0} * m {1} * m {2}

private theorem reusedScalarWeight_measurable (D : Trial) (S : PrivateForkScalarRowOnV6 D) :
    Measurable (fun p : Level × Level => reusedScalarWeight D p.1 p.2) := by
  let h := reusedScalarBlock_measurable D S
  unfold reusedScalarWeight
  exact ((((h {0,1,2}).sub ((h {0}).mul (h {1,2}))).sub ((h {1}).mul (h {0,2}))).sub
    ((h {2}).mul (h {0,1}))).add (((measurable_const.mul (h {0})).mul (h {1})).mul (h {2}))

private theorem reusedScalarWeight_variation (D : Trial) (S : PrivateForkScalarRowOnV6 D) (z : Level) :
    (∀ q ∈ Ioo (0 : Level) z, |reusedScalarWeight D q z| ≤ 6) ∧
      eVariationOn (fun q => reusedScalarWeight D q z) (Ioo (0 : Level) z) ≤ 78 :=
  scalarCumulant_variation_of_blocks (Ioo (0 : Level) z) (fun B q => reusedScalarBlock D B q z)
    (fun B q hq => (reusedScalarBlock_variation D S B z).1 q hq)
    (fun B => (reusedScalarBlock_variation D S B z).2)

open private overlap_on_nativePair from SKUpper.Native.PhysicalSummandForkMarginals
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

theorem bothFreshReused_nativeSquare {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (q : Level) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s))
    (hq : 0 < q) (hqz : q < freeQuantile D w) (hz : freeQuantile D w < 1) :
    let A := (singleForkRealizedAppendsV4 q choices realized).val
    let X := A.summand (bothFreshReusedFirst A w) (bothFreshReusedSecond A w)
    physicalSourceMoment D X 0 1 (fun _ => 1) = replicaDefectSquare D (freeQuantile D w) := by
  intro A X
  obtain ⟨e, _, _, hPair, same, distinct, meets, _⟩ :=
    bothFreshReused_fingerprint D q choices realized w hw hq hqz hz
  have hm : pairMeet X.history.original X.first = freeQuantile D w := by
    rw [← hPair, meets]
    rfl
  rw [physicalSourceMoment_eq_reusedReplicaSquare dom X 0 1 same distinct, hm]

private theorem replicaSquare_eq_defect_sub_mean (D : Trial) (hρ : 0 < D.ρ) (z : Level) :
    replicaDefectSquare D z =
      singleForkReplicaDefectV4 D z - (expectedSelfOverlap D z - (z : ℝ)) ^ 2 := by
  let ν := (replicaLaw D z).map Prod.snd
  let _ : IsProbabilityMeasure (replicaLaw D z) := by unfold replicaLaw; infer_instance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  let m := expectedSelfOverlap D z
  let X := fun p : SpinPair D.N => overlap D.N p.1 p.2
  have hmean : ∫ p, X p ∂ν = m := overlap_on_nativePair D hρ z
  have hzero : (∫ p, X p - m ∂ν) = 0 := by
    rw [integral_sub (Integrable.of_finite (f := X)) (integrable_const m), hmean]
    simp
  have hdiff :
      (∫ p, (X p - (z : ℝ)) ^ 2 ∂ν) =
        (∫ p, (X p - m) ^ 2 ∂ν) + (m - (z : ℝ)) ^ 2 := by
    have he : (fun p => (X p - (z : ℝ)) ^ 2) =
        fun p => ((X p - m) ^ 2 + (2 * (m - (z : ℝ))) * (X p - m)) +
          (m - (z : ℝ)) ^ 2 := funext fun _ => by ring
    rw [he, integral_add Integrable.of_finite (integrable_const _),
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hzero]
    simp
  have hz : (∫ p, (X p - (z : ℝ)) ^ 2 ∂ν) = singleForkReplicaDefectV4 D z := by
    rw [integral_map measurable_snd.aemeasurable
      (measurable_of_finite (fun p => (X p - (z : ℝ)) ^ 2)).aestronglyMeasurable]
    rfl
  rw [← hz, hdiff, add_sub_cancel_right]
  rfl

private theorem replicaSquare_measurable (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (replicaDefectSquare D) := by
  have hm : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable
  have hd : Measurable (singleForkReplicaDefectV4 D) :=
    measurable_vectorConditionalReplicaDefect D.positiveSize D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' (sub_lt_self _ hρ)
  rw [funext (replicaSquare_eq_defect_sub_mean D hρ)]
  exact hd.sub ((hm.sub measurable_subtype_coe).pow_const 2)

private theorem replicaSquare_nonneg (D : Trial) (z : Level) : 0 ≤ replicaDefectSquare D z :=
  integral_nonneg fun _ => sq_nonneg _

private theorem replicaSquare_le (D : Trial) (hρ : 0 < D.ρ) (z : Level) :
    replicaDefectSquare D z ≤ singleForkReplicaDefectV4 D z := by
  rw [replicaSquare_eq_defect_sub_mean D hρ]
  exact sub_le_self _ (sq_nonneg _)

def bothFreshReusedRankDomain (D : Trial) : Set (Fin 1 → ℝ) :=
  {r | r 0 ∈ Ioo 0 (1-D.s) ∧ freeQuantile D (r 0) ∈ Ioo (0 : Level) 1}

theorem bothFreshReusedRankDomain_measurable (D : Trial) : MeasurableSet (bothFreshReusedRankDomain D) :=
  (measurable_pi_apply 0 measurableSet_Ioo).inter
    (((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
      (measurable_pi_apply 0)) measurableSet_Ioo)

def bothFreshReusedNativePay (D : Trial) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (q : Level) (w : ℝ) : ℝ :=
  let A := (singleForkRealizedAppendsV4 q choices realized).val
  let u := bothFreshReusedFirst A w
  let v := bothFreshReusedSecond A w
  let U := u.apply A.first
  (u.coefficient D A.base.skeleton * v.coefficient D U.after.skeleton) *
    (sourcePrefactor D false * singleForkBothFreshPart A true u v)

def bothFreshReusedRow (D : Trial) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (q : Level) (r : Fin 1 → ℝ) : ℝ :=
  if r ∈ bothFreshReusedRankDomain D ∧ q ∈ Ioo (0 : Level) (freeQuantile D (r 0)) then
    bothFreshReusedNativePay D choices realized q (r 0)
  else 0

private theorem nativePay_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (S : PrivateForkScalarRowOnV6 D)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (q : Level) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s)) (hq : 0 < q)
    (hqz : q < freeQuantile D w) (hz : freeQuantile D w < 1) :
    bothFreshReusedNativePay D choices realized q w =
      (sourcePrefactor D false * cdf D (freeQuantile D w)) *
        reusedScalarWeight D q (freeQuantile D w) * replicaDefectSquare D (freeQuantile D w) := by
  let A := (singleForkRealizedAppendsV4 q choices realized).val
  let u := bothFreshReusedFirst A w
  let v := bothFreshReusedSecond A w
  let X := A.summand u v
  let z := freeQuantile D w
  obtain ⟨e, he₀, he₁, hePair, same, _, meets, origin, c₁, c₂, _, _⟩ :=
    bothFreshReused_fingerprint D q choices realized w hw hq hqz hz
  have hpart : singleForkBothFreshPart A true u v =
      scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) := by
    unfold singleForkBothFreshPart
    change (if (isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second)) =
      true ∧ repeatedCreation (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) =
      true then _ else 0) = _
    rw [← same, origin]
    simp [isDrawn, repeatedCreation]
    rfl
  have hB (B : Finset (Fin 3)) : scalarPairMoment D X 0 1 B = reusedScalarBlock D B q z :=
    reusedScalarBlock_eq_actual D S X B q z hqz.le e he₀ he₁ hePair same meets
  have hscalar : scalarSourceCumulant D X 0 1 = reusedScalarWeight D q z := by
    simp only [scalarSourceCumulant, reusedScalarWeight, hB]
  change (u.coefficient D A.base.skeleton * v.coefficient D (u.apply A.first).after.skeleton) *
    (sourcePrefactor D false * singleForkBothFreshPart A true u v) = _
  rw [c₁, c₂, hpart, hscalar, bothFreshReused_nativeSquare dom q choices realized w hw hq hqz hz]
  ring

theorem bothFreshReusedRow_measurable {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    Measurable (Function.uncurry (bothFreshReusedRow D choices realized)) := by
  classical
  let S := privateForkScalarRowOnV6_of_variance trialVarianceTransportV4 dom.2.2
  let z := fun p : Level × (Fin 1 → ℝ) => freeQuantile D (p.2 0)
  have mz : Measurable z :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
      ((measurable_pi_apply 0).comp measurable_snd)
  let P : Set (Level × (Fin 1 → ℝ)) :=
    {p | p.2 ∈ bothFreshReusedRankDomain D ∧ p.1 ∈ Ioo (0 : Level) (z p)}
  have hP : MeasurableSet P := by
    have hq : Measurable (Prod.fst : Level × (Fin 1 → ℝ) → Level) := measurable_fst
    have hzero : Measurable (fun _ : Level × (Fin 1 → ℝ) => (0 : Level)) := measurable_const
    have hstart : MeasurableSet {p : Level × (Fin 1 → ℝ) | (0 : Level) < p.1} :=
      measurableSet_lt hzero hq
    have hstop : MeasurableSet {p : Level × (Fin 1 → ℝ) | p.1 < z p} :=
      measurableSet_lt hq mz
    exact (measurable_snd (bothFreshReusedRankDomain_measurable D)).inter (hstart.inter hstop)
  let f := fun p : Level × (Fin 1 → ℝ) => (sourcePrefactor D false * cdf D (z p)) *
    reusedScalarWeight D p.1 (z p) * replicaDefectSquare D (z p)
  have mf : Measurable f :=
    ((measurable_const.mul ((Paper.parisiCDF_monotone D.profile.val).measurable.comp (measurable_subtype_coe.comp mz))).mul
      ((reusedScalarWeight_measurable D S).comp (measurable_fst.prodMk mz))).mul
      ((replicaSquare_measurable D hρ).comp mz)
  have eq : Function.uncurry (bothFreshReusedRow D choices realized) = P.indicator f := by
    funext p
    by_cases hp : p ∈ P
    · rw [indicator_of_mem hp]
      change p.2 ∈ bothFreshReusedRankDomain D ∧
        p.1 ∈ Ioo (0 : Level) (freeQuantile D (p.2 0)) at hp
      change bothFreshReusedRow D choices realized p.1 p.2 = f p
      rw [bothFreshReusedRow, ite_eq_left hp]
      exact nativePay_eq dom S choices realized p.1 (p.2 0) hp.1.1 hp.2.1 hp.2.2 hp.1.2.2
    · rw [indicator_of_notMem hp]
      change ¬ (p.2 ∈ bothFreshReusedRankDomain D ∧
        p.1 ∈ Ioo (0 : Level) (freeQuantile D (p.2 0))) at hp
      change bothFreshReusedRow D choices realized p.1 p.2 = 0
      rw [bothFreshReusedRow, ite_eq_right hp]
  rw [eq]
  exact mf.indicator hP

theorem bothFreshReused_budget (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    let law := (reservedRankLawV4 D 1).restrict (bothFreshReusedRankDomain D)
    let value := fun q => ∫ r, bothFreshReusedRow D choices realized q r ∂law
    let B := (96 * (D.β ^ 4 / 8)) * defect D
    Measurable value ∧ (∀ q, |value q| ≤ B) ∧ eVariationOn value univ ≤ ENNReal.ofReal B := by
  classical
  intro law value B
  let row := bothFreshReusedRow D choices realized
  let C := D.β ^ 4 / 8
  let S := privateForkScalarRowOnV6_of_variance trialVarianceTransportV4 dom.2.2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hn : 0 ≤ 96 * C := by positivity
  have hrow : ∀ᵐ r ∂law,
      (∀ q ∈ (univ : Set Level), |row q r| ≤ (96 * C) * singleForkNamedRankPrice D 0 0 r) ∧
      eVariationOn (fun q => row q r) univ ≤
        ENNReal.ofReal ((96 * C) * singleForkNamedRankPrice D 0 0 r) := by
    filter_upwards [ae_restrict_mem (μ := reservedRankLawV4 D 1)
      (bothFreshReusedRankDomain_measurable D)] with r hr
    let z := freeQuantile D (r 0)
    let cell := Ioo (0 : Level) z
    let P := singleForkNamedRankPrice D (0 : Fin 1) (0 : Fin 1) r
    let w := fun q => (sourcePrefactor D false * cdf D z) * reusedScalarWeight D q z
    let F := fun _ : Level => replicaDefectSquare D z
    have hP : 0 ≤ P := singleForkNamedRankPrice_nonneg D _ _ r
    have he : P = singleForkReplicaDefectV4 D z :=
      Real.mul_self_sqrt (vectorConditionalReplicaDefect_bounds D.positiveSize _ _ _ _ _ _).1
    have ha : ∀ q ∈ cell, |F q| ≤ P := by
      intro q _
      change |replicaDefectSquare D z| ≤ P
      rw [abs_of_nonneg (replicaSquare_nonneg D z), he]
      exact replicaSquare_le D hρ z
    have hF : eVariationOn F cell ≤ ENNReal.ofReal P := by
      rw [(eVariationOn.eq_zero_iff F).2 (fun _ _ _ _ => edist_self _)]
      exact bot_le
    have hweight : |sourcePrefactor D false * cdf D z| ≤ C := by
      have hcdf : 0 ≤ cdf D z := Paper.parisiCDF_nonneg D.profile.val z
      have hle : cdf D z ≤ 1 := Paper.parisiCDF_le_one D.profile.val z
      rw [abs_mul, abs_of_nonneg hcdf]
      exact (mul_le_mul (sourcePrefactor_bound D) hle hcdf hC).trans_eq (mul_one _)
    obtain ⟨amp, var⟩ := reusedScalarWeight_variation D S z
    have hw : ∀ q ∈ cell, |w q| ≤ 6 * C := by
      intro q hq
      dsimp only [w]
      rw [abs_mul, mul_comm 6]
      exact mul_le_mul hweight (amp q hq) (abs_nonneg _) hC
    have hwVar : eVariationOn w cell ≤ ENNReal.ofReal (78 * C) := by
      have normBound {f : Level → ℝ} {U : ℝ} (h : ∀ q ∈ cell, |f q| ≤ U) :
          ∀ q ∈ cell, ‖f q‖ₑ ≤ ENNReal.ofReal U := by
        intro q hq
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (h q hq)
      let const := fun _ : Level => sourcePrefactor D false * cdf D z
      have hc : eVariationOn const cell = 0 :=
        (eVariationOn.eq_zero_iff _).2 (fun _ _ _ _ => edist_self _)
      refine (eVariationOn_fun_mul_le (s := cell) (f := const)
        (g := fun q => reusedScalarWeight D q z)
        (normBound (fun _ _ => hweight)) (normBound amp)).trans ?_
      rw [hc, mul_zero, add_zero, mul_comm 78 C, ENNReal.ofReal_mul hC]
      have h : eVariationOn (fun q => reusedScalarWeight D q z) cell ≤ ENNReal.ofReal (78 : ℝ) :=
        by simpa using var
      gcongr
    have rowEq : (fun q => row q r) = cell.indicator (fun q => w q * F q) := by
      funext q
      by_cases hq : q ∈ cell
      · change bothFreshReusedRow D choices realized q r = _
        rw [bothFreshReusedRow, ite_eq_left ⟨hr,hq⟩, indicator_of_mem hq]
        exact nativePay_eq dom S choices realized q (r 0) hr.1 hq.1 hq.2 hr.2.2
      · change bothFreshReusedRow D choices realized q r = _
        rw [bothFreshReusedRow, ite_eq_right (fun h => hq h.2), indicator_of_notMem hq]
    obtain ⟨hp,hv⟩ := singleForkWeightedCell_indicator_variation ordConnected_Ioo
      (A := 6 * C) (V := 78 * C) (B := P) (by positivity) (by positivity) hP ha hF hw hwVar
    have hconstant : 3 * (6 * C) + 78 * C = 96 * C := by ring
    rw [hconstant] at hv
    refine ⟨fun q _ => ?_, rowEq.symm ▸ hv⟩
    rw [show row q r = _ from congrFun rowEq q]
    exact (hp q).trans (mul_le_mul_of_nonneg_right (by linarith) hP)
  have h := singleForkNamedRankVariation hρ (0 : Fin 1) (0 : Fin 1)
    (bothFreshReusedRankDomain D) (s := (univ : Set Level)) row hn
    (bothFreshReusedRow_measurable dom hρ choices realized) hrow
  simpa only [ite_true, mem_univ, forall_true_left] using h

theorem bothFreshReused_positiveCoefficient (D : Trial) (q : Level) (choices : SourceChoices D)
    (realized : RealizedSourceChoices D choices) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s))
    (hq : 0 < q) (hqz : q < freeQuantile D w) (hz : freeQuantile D w < 1) :
    let A := (singleForkRealizedAppendsV4 q choices realized).val
    let u := bothFreshReusedFirst A w
    let v := bothFreshReusedSecond A w
    0 < u.coefficient D A.base.skeleton * v.coefficient D (u.apply A.first).after.skeleton := by
  intro A u v
  obtain ⟨_, _, _, _, _, _, _, _, c₁, c₂, _, _⟩ :=
    bothFreshReused_fingerprint D q choices realized w hw hq hqz hz
  rw [c₁, c₂, mul_one]
  exact D.floorRange.1.trans_le
    (parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property _)

theorem bothFreshReused_positiveCell (D : Trial) (atomless : ∀ z : Level, freeMeasure D {z} = 0) :
    ∃ q : Level, 0 < q ∧
      0 < reservedRankLawV4 D 1 {r | r ∈ bothFreshReusedRankDomain D ∧ q < freeQuantile D (r 0)} := by
  let Q := freeQuantile D
  let m := 1 - D.s
  let ν := freeRanks D.s
  have hm : 0 < m := by dsimp only [m]; linarith [D.floorRange.2]
  have hQ : Monotone Q := QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s
  have hQm : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : ν.map Q = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hflat {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ m) (hab : a < b)
      (he : Q a = Q b) : False := by
    have hsub : Ioo a b ⊆ Q ⁻¹' {Q a} :=
      fun x hx => le_antisymm ((hQ hx.2.le).trans_eq he.symm) (hQ hx.1.le)
    have hz : ν (Q ⁻¹' {Q a}) = 0 := by
      rw [← Measure.map_apply hQm (measurableSet_singleton _), hmap, atomless]
    have hpos : 0 < ν (Ioo a b) := by
      unfold ν freeRanks
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioo ha hb),
        Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (not_lt_of_ge ((measure_mono hsub).trans_eq hz)) hpos
  let a := m / 3
  let b := 2 * m / 3
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : b < m := by dsimp [b]; linarith
  have Q₀ : (0 : Level) < Q a := by
    apply lt_of_le_of_ne (show (0 : Level) ≤ Q a from (Q a).property.1)
    intro he
    have eq : Q 0 = Q a := by
      refine le_antisymm (hQ ha.le) ?_
      rw [← he]
      exact (Q 0).property.1
    exact hflat le_rfl (hab.trans hb).le ha eq
  have Q₁ : Q b < (1 : Level) := by
    apply lt_of_le_of_ne (show Q b ≤ (1 : Level) from (Q b).property.2)
    intro he
    have eq : Q b = Q m := le_antisymm (hQ hb.le)
      ((show Q m ≤ (1 : Level) from (Q m).property.2).trans_eq he.symm)
    exact hflat (ha.trans hab).le le_rfl hb eq
  let q : Level := ⟨(Q a : ℝ) / 2, by constructor <;> linarith [(Q a).property.1,(Q a).property.2]⟩
  have hq : 0 < q := by
    change (0 : ℝ) < (Q a : ℝ) / 2
    exact half_pos (show 0 < (Q a : ℝ) from Q₀)
  have hqa : q < Q a := by
    change (Q a : ℝ) / 2 < (Q a : ℝ)
    exact half_lt_self (show 0 < (Q a : ℝ) from Q₀)
  let mask := {r : Fin 1 → ℝ | r ∈ bothFreshReusedRankDomain D ∧ q < Q (r 0)}
  have contained : Set.pi univ (fun _ : Fin 1 => Ioo a b) ⊆ mask := by
    intro r hr
    have h := hr 0 trivial
    exact ⟨⟨⟨ha.trans h.1,h.2.trans hb⟩, Q₀.trans_le (hQ h.1.le), (hQ h.2.le).trans_lt Q₁⟩,
      hqa.trans_le (hQ h.1.le)⟩
  have pos := singleForkRankMask_pos D (mask := mask) (fun _ => a) (fun _ => b)
    (fun _ => ⟨ha.le,hab,hb.le⟩) contained
  rw [Measure.restrict_apply_univ] at pos
  exact ⟨q,hq,pos⟩

end SKUpper.Route
