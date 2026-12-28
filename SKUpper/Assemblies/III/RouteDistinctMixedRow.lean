module
public import SKUpper.Assemblies.III.SignedDistinctCreationV5
public import SKUpper.Assemblies.III.OriginalThermalPacketGeometryV6
public import SKUpper.Route.ThermalPhaseSchedule
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.PairedReservedFreshPhysicalV6
import all SKUpper.Assemblies.III.PairedReservedFreshV6
import all SKUpper.Assemblies.III.ReservedPrivateForkMomentV6
import all SKUpper.Assemblies.III.ReservedClassSevenNative
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper.Route.DistinctMixedRow

set_option backward.isDefEq.respectTransparency false

def addressNamedRank {v : ℕ} (name : ℕ) : AddressChoice v → List (ℕ × ℝ)
  | .inl _ => []
  | .inr (_,w) => [(name,w)]

def namedCreationRanks {v k : ℕ} (name : ℕ) : WithinMove v k → List (ℕ × ℝ)
  | .oldPair _ _ _ => []
  | .oldFresh _ a | .same a => addressNamedRank name a
  | .separate a b => addressNamedRank name a ++ addressNamedRank (name+1) b
  | .branch a w => addressNamedRank name a ++ [(name+1,w)]

private theorem addressNamedRank_map {v : ℕ} (name : ℕ) (a : AddressChoice v) :
    (addressNamedRank name a).map Prod.snd = choiceRanks a := by
  rcases a with _ | ⟨_,_⟩ <;> rfl

theorem namedCreationRanks_map {v k : ℕ} (name : ℕ) (u : WithinMove v k) :
    (namedCreationRanks name u).map Prod.snd = u.creationRanks := by
  cases u <;> simp [namedCreationRanks, WithinMove.creationRanks, addressNamedRank_map]

private theorem choice_rank_name {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {name : ℕ} {i : Fin (B.after.vertices+1)} {b : AddressChoice H.vertices}
    (hL : Located B (choiceAddress D H.skeleton b) i) (hb : legalChoice D H.skeleton b)
    {m : HistoryMark B.after.vertices} {w : ℝ}
    (hm : m ∈ newChoiceMark name i b) (hw : m.rank = some w) :
    (m.name,w) ∈ addressNamedRank name b ∧ B.after.skeleton.level m.vertex = freeQuantile D w := by
  refine ⟨?_, (newChoiceMark_rank_level hL hb hm hw).2⟩
  rcases b with j | ⟨j,r⟩
  · simp [newChoiceMark] at hm
  · simp only [newChoiceMark, List.mem_singleton] at hm
    subst m
    cases Option.some.inj hw
    simp [addressNamedRank]

private theorem appendMarks_rank_name {D : Trial} {k : ℕ} {H : HistoryTree k} {B : AddressedAppend H}
    {extra : List (HistoryMark B.after.vertices)} {L : List (ℕ × ℝ)} (hB : AppendMarks B extra)
    (hextra : ∀ m ∈ extra, ∀ w, m.rank = some w →
      (m.name,w) ∈ L ∧ B.after.skeleton.level m.vertex = freeQuantile D w)
    {m : HistoryMark B.after.vertices} {w : ℝ} (hm : m ∈ B.after.marks) (hw : m.rank = some w) :
    (∃ n ∈ H.marks, n.name = m.name ∧ n.rank = some w ∧
      B.after.skeleton.level m.vertex = H.skeleton.level n.vertex) ∨
      ((m.name,w) ∈ L ∧ B.after.skeleton.level m.vertex = freeQuantile D w) := by
  rw [hB.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    exact Or.inl ⟨n, hn, rfl, hw, keep_level B n.vertex⟩
  · exact Or.inr (hextra m hm w hw)

private theorem move_rank_name {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : legalMove D H.skeleton u) {m : HistoryMark (u.apply A).after.vertices} {w : ℝ}
    (hm : m ∈ (u.apply A).after.marks) (hw : m.rank = some w) :
    (∃ n ∈ H.marks, n.name = m.name ∧ n.rank = some w ∧
      (u.apply A).after.skeleton.level m.vertex = H.skeleton.level n.vertex) ∨
      ((m.name,w) ∈ namedCreationRanks H.nextMark u ∧
        (u.apply A).after.skeleton.level m.vertex = freeQuantile D w) := by
  cases u with
  | oldPair a b hab =>
    exact appendMarks_rank_name (hA.1 a b hab).2.2.2 (by simp) hm hw
  | oldFresh a b =>
    obtain ⟨i, hi, _, _, _, h⟩ := hA.2.1 a b hu
    exact appendMarks_rank_name h (fun _ hj _ hq => choice_rank_name hi hu hj hq) hm hw
  | separate b c =>
    obtain ⟨i, j, hi, hj, _, _, _, _, h⟩ := hA.2.2.1 b c hu.1 hu.2
    refine appendMarks_rank_name h (fun n hn r hr => ?_) hm hw
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨hx, ht⟩ := choice_rank_name hi hu.1 hn hr
      exact ⟨List.mem_append.2 (Or.inl hx), ht⟩
    · obtain ⟨hx, ht⟩ := choice_rank_name hj hu.2 hn hr
      exact ⟨List.mem_append.2 (Or.inr hx), ht⟩
  | same b =>
    obtain ⟨i, hi, _, _, _, _, h⟩ := hA.2.2.2.1 b hu
    exact appendMarks_rank_name h (fun _ hj _ hq => choice_rank_name hi hu hj hq) hm hw
  | branch b r =>
    obtain ⟨i, j, hi, _, hj, _, _, _, _, _, _, h⟩ := hA.2.2.2.2.1 b r hu.1 hu.2.1 hu.2.2
    refine appendMarks_rank_name h (fun n hn x hx => ?_) hm hw
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨ha, ht⟩ := choice_rank_name hi hu.1 hn hx
      exact ⟨List.mem_append.2 (Or.inl ha), ht⟩
    · simp only [List.mem_singleton] at hn
      subst n
      cases Option.some.inj hx
      exact ⟨List.mem_append.2 (Or.inr (by simp)), hj⟩

private theorem baseUnranked {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (m : HistoryMark A.val.base.vertices) (hm : m ∈ A.val.base.marks) : m.rank = none := by
  have h := A.val.base.marksBelow m hm
  rw [A.property.2.2.2] at h
  have hname : m.name = 0 ∨ m.name = 1 := by omega
  obtain ⟨a, ha, h₀, hr₀, _⟩ := A.property.2.1
  obtain ⟨b, hb, h₁, hr₁, _⟩ := A.property.2.2.1
  rcases hname with hname | hname
  · exact (congrArg HistoryMark.rank (A.val.base.marksNamed m hm a ha (hname.trans h₀.symm))).trans hr₀
  · exact (congrArg HistoryMark.rank (A.val.base.marksNamed m hm b hb (hname.trans h₁.symm))).trans hr₁

theorem protected_drawnName_rank {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (ab : Fin (A.val.summand u v).arity × Fin (A.val.summand u v).arity) {name : ℕ} {w : ℝ}
    (h : (A.val.summand u v).history.testedOrigin ab = .drawn name w) :
    (name,w) ∈ namedCreationRanks A.val.base.nextMark u ++
      namedCreationRanks (u.apply A.val.first).after.nextMark v ∧
      pairMeet (A.val.summand u v).history.original ab = freeQuantile D w := by
  obtain ⟨m, hm, hn, hr, ht⟩ := testedOrigin_mark h
  have hmLevel : (A.val.summand u v).history.skeleton.level m.vertex =
      pairMeet (A.val.summand u v).history.original ab := ht ▸ testedVertex_level _ ab
  rcases move_rank_name (A.val.secondGeometry u) v hv hm hr with ⟨n, hn₀, hn₁, hn₂, hn₃⟩ | ⟨hh, hl⟩
  · rcases move_rank_name A.val.firstGeometry u hu hn₀ hn₂ with ⟨a, ha, _, hnone, _⟩ | ⟨hh, hl⟩
    · rw [baseUnranked A a ha] at hnone
      cases hnone
    · rw [hn₁.trans hn] at hh
      exact ⟨List.mem_append.2 (Or.inl hh), hmLevel.symm.trans (hn₃.trans hl)⟩
  · rw [hn] at hh
    exact ⟨List.mem_append.2 (Or.inr hh), hmLevel.symm.trans hl⟩

private theorem legal_of_nonzero {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    (u : WithinMove v k) (h : u.coefficient D T ≠ 0) : legalMove D T u := by
  have hAddr {b : AddressChoice v} (h : addressCoefficient D T b ≠ 0) : legalChoice D T b := by
    by_contra hb
    exact h (by simp [addressCoefficient, hb])
  cases u with
  | oldPair _ _ _ => trivial
  | oldFresh _ b => exact hAddr (fun e => h (by simp [WithinMove.coefficient, e]))
  | separate b c =>
    exact ⟨hAddr (fun e => h (by simp [WithinMove.coefficient, e])),
      hAddr (fun e => h (by simp [WithinMove.coefficient, e]))⟩
  | same b => exact hAddr (fun e => h (by simp [WithinMove.coefficient, e]))
  | branch b w =>
    have hw : w ∈ Ioo 0 (1 - D.s) ∧ (choiceAddress D T b).2 < freeQuantile D w := by
      by_contra he
      exact h (ite_eq_right he)
    exact ⟨hAddr (fun e => h (by simp [WithinMove.coefficient, hw, e])), hw.1, hw.2⟩

private theorem prescribed_other_origin {strict rankFirst : Bool} {O Q : TestedOrigin}
    {name : ℕ} {w : ℝ}
    (hdraw : (if rankFirst then O else Q) = .drawn name w)
    (hclass : componentClass strict O Q (if rankFirst then .prefix else .thermal)
      (if rankFirst then .thermal else .prefix) .whole = some (7 : Fin 13)) :
    (if rankFirst then Q else O) = .earlier ∨ (if rankFirst then Q else O) = .later := by
  cases rankFirst <;> cases O <;> cases Q <;> simp_all [componentClass]

abbrev prefixSlot (rankFirst : Bool) : Fin 3 := if rankFirst then 1 else 2
abbrev thermalSlot (rankFirst : Bool) : Fin 3 := if rankFirst then 2 else 1

def pairPart {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H) (slot : Fin 3)
    (part : OverlapPart) (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  physicalPairPart D X.history.original (X.pair 2 3 slot) y.1 y.2.1 (y.2.2 slot) part

theorem prefixSquare_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {H : HistoryTree 4} (X : ConnectedSummand H)
    (slot : Fin 3) (hne : (X.pair 2 3 slot).1 ≠ (X.pair 2 3 slot).2) :
    (∫ y, (pairPart X slot .prefix y)^2 ∂physicalSummandLaw D X 2 3) =
      selfVariance D (pairMeet X.history.original (X.pair 2 3 slot)) := by
  let q := pairMeet X.history.original (X.pair 2 3 slot)
  let f (z : Couplings D.N × (Fin D.N → ℝ)) := (enteringSelf D q z.1 z.2 - expectedSelfOverlap D q)^2
  have hf : Measurable f := ((measurable_enteringSelf_uncurry D q).sub_const _).pow_const 2
  let read : ObservedTreeSample D.N X.arity 3 → Couplings D.N × (Fin D.N → ℝ) := fun y => (y.1,y.2.2 slot)
  have hr : Measurable read := measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)
  have hMap := (ReservedClassSeven.pairMarginals_of_joint domain hρ X slot hne).1
  calc
    _ = ∫ z, f z ∂(physicalSummandLaw D X 2 3).map read :=
      (integral_map hr.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ z, f z ∂(physicalLaw D).map (physicalLawForkEntrance D q) := by
      rw [show (physicalSummandLaw D X 2 3).map read = physicalNativeForkState D q from hMap,
        physicalNativeForkState_eq_physicalLaw_map]
    _ = _ := by
      rw [integral_map (measurable_physicalLawForkEntrance D q).aemeasurable hf.aestronglyMeasurable]
      simp only [q, f, enteringSelf_physicalLawForkEntrance, selfVariance, centeredSelf]

private theorem mixedMoment_abs_le {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (rankFirst : Bool) :
    let μ := physicalSummandLaw D X 2 3
    let f := pairPart X (prefixSlot rankFirst) .prefix
    let g := pairPart X (thermalSlot rankFirst) .thermal
    |physicalComponentMoment (D := D) q X (if rankFirst then .prefix else .thermal)
      (if rankFirst then .thermal else .prefix) .whole| ≤
      (2 * signedMesh D) * (Real.sqrt (∫ y, (f y)^2 ∂μ) * Real.sqrt (∫ y, (g y)^2 ∂μ)) := by
  intro μ f g
  let _ : IsProbabilityMeasure μ := ReservedClassSeven.protectedSummandIsProbability X
  have hfm : Measurable f := measurable_physicalPairPart X.history.original _ _ _
  have hgm : Measurable g := measurable_physicalPairPart X.history.original _ _ _
  have hf₂ : Integrable (fun y => (f y)^2) μ := by
    apply Integrable.of_bound (hfm.pow_const 2).aestronglyMeasurable 1
    refine .of_forall fun y => ?_
    have h := (physicalPairPart_bound X.history.original (X.pair 2 3 (prefixSlot rankFirst))
      (prefixSlot rankFirst) y).1
    change |f y| ≤ 1 at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).2 h
  have hg₂ : Integrable (fun y => (g y)^2) μ := by
    apply Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable 4
    refine .of_forall fun y => ?_
    have h := (physicalPairPart_bound X.history.original (X.pair 2 3 (thermalSlot rankFirst))
      (thermalSlot rankFirst) y).2
    change |g y| ≤ 2 at h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hg := (sq_le_sq₀ (abs_nonneg (g y)) (by norm_num : (0 : ℝ) ≤ 2)).2 h
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hg
  obtain ⟨hi, hCS⟩ := abs_integral_product_le hf₂ hg₂ hfm.aestronglyMeasurable hgm.aestronglyMeasurable
  let clipRead := fun y : ObservedTreeSample D.N X.arity 3 => physicalProtectedPart q X y .whole
  have hT : 0 ≤ signedMesh D := ReservedClassSeven.endpointWidth_nonneg' D
  have hclip (y : ObservedTreeSample D.N X.arity 3) : |clipRead y| ≤ 2 * signedMesh D := by
    change |clip (signedMesh D) (overlap D.N (y.2.1 (X.original 2)) (y.2.1 (X.original 3)) -
      expectedSelfOverlap D q) - clipMean D q| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (ReservedClassSeven.abs_clip_le_radius hT _)
      (show |clipMean D q| ≤ signedMesh D from ReservedClassSeven.abs_clipMean_le_radius D q)).trans_eq
        (by ring))
  have hbound : Integrable (fun y => (2 * signedMesh D) * (|f y| * |g y|)) μ := by
    simpa only [abs_mul] using hi.abs.const_mul (2 * signedMesh D)
  have hmoment : physicalComponentMoment (D := D) q X (if rankFirst then .prefix else .thermal)
      (if rankFirst then .thermal else .prefix) .whole = (∫ y, clipRead y * (f y * g y) ∂μ) := by
    unfold physicalComponentMoment
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    cases rankFirst <;> simp only [clipRead, f, g, prefixSlot, thermalSlot, pairPart, ConnectedSummand.pair,
      Bool.false_eq_true, ite_false, ite_true] <;> ring
  rw [hmoment, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, (2 * signedMesh D) * (|f y| * |g y|) ∂μ := by
      apply norm_integral_le_of_norm_le hbound
      refine .of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hclip y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (2 * signedMesh D) * (∫ y, |f y| * |g y| ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hCS (mul_nonneg (by norm_num) hT)

theorem classEightMixed_of_paid {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {p q : Level}
    (A : protectedAppendsChoice D p q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : u.coefficient D A.val.base.skeleton ≠ 0)
    (hv : v.coefficient D (u.apply A.val.first).after.skeleton ≠ 0)
    (strict rankFirst : Bool) {name : ℕ} {w : ℝ}
    (hdraw : let X := A.val.summand u v
      X.history.testedOrigin (X.pair 2 3 (prefixSlot rankFirst)) = .drawn name w)
    (hclass : let X := A.val.summand u v
      componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
        (if rankFirst then .prefix else .thermal) (if rankFirst then .thermal else .prefix) .whole = some 7) :
    let X := A.val.summand u v
    let b := pairMeet X.history.original (X.pair 2 3 (thermalSlot rankFirst))
    let μ := physicalSummandLaw D X 2 3
    (name,w) ∈ namedCreationRanks A.val.base.nextMark u ++
        namedCreationRanks (u.apply A.val.first).after.nextMark v ∧
      (b = q ∨ b = p) ∧
      (∫ y, (pairPart X (prefixSlot rankFirst) .prefix y)^2 ∂μ) = selfVariance D (freeQuantile D w) ∧
      (∫ y, (pairPart X (thermalSlot rankFirst) .thermal y)^2 ∂μ) = physicalThermalSquare D b ∧
      |physicalComponentMoment (D := D) q X (if rankFirst then .prefix else .thermal)
        (if rankFirst then .thermal else .prefix) .whole| ≤ (2 * signedMesh D) *
          (Real.sqrt (selfVariance D (freeQuantile D w)) * Real.sqrt (physicalThermalSquare D b)) := by
  intro X b μ
  let jp := prefixSlot rankFirst
  let jt := thermalSlot rankFirst
  have hul := legal_of_nonzero A.val.base.skeleton u hu
  have hvl := legal_of_nonzero (u.apply A.val.first).after.skeleton v hv
  obtain ⟨hSlot, hMeet⟩ := protected_drawnName_rank A u v hul hvl (X.pair 2 3 jp) hdraw
  have hDraw : (if rankFirst then X.history.testedOrigin X.first else X.history.testedOrigin X.second) =
      .drawn name w := by
    cases rankFirst <;> exact hdraw
  have hOrig : X.history.testedOrigin (X.pair 2 3 jt) = .earlier ∨
      X.history.testedOrigin (X.pair 2 3 jt) = .later := by
    have h := prescribed_other_origin hDraw hclass
    cases rankFirst <;> exact h
  have hLevels := protectedAppend_originalMeetLevelsV6 A u v hul hvl (X.pair 2 3 jt)
  have hb : b = q ∨ b = p := hOrig.imp hLevels.1 hLevels.2
  have hP := prefixSquare_eq domain hρ X jp (A.val.pair_neV6 u v jp)
  rw [hMeet] at hP
  have hT : (∫ y, (pairPart X jt .thermal y)^2 ∂μ) = physicalThermalSquare D b :=
    physicalSummand_thermalSquare_eqV6 domain hρ X 2 3 jt (A.val.pair_neV6 u v jt)
  refine ⟨hSlot, hb, hP, hT, ?_⟩
  have hBound := mixedMoment_abs_le (D := D) X q rankFirst
  dsimp only at hBound
  change (∫ y, (pairPart X (prefixSlot rankFirst) .prefix y)^2 ∂physicalSummandLaw D X 2 3) = _ at hP
  change (∫ y, (pairPart X (thermalSlot rankFirst) .thermal y)^2 ∂physicalSummandLaw D X 2 3) = _ at hT
  rw [hP, hT] at hBound
  exact hBound

private def phaseChoice {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q)
    (tied : Bool) : protectedAppendsChoice D (if tied then q else p) q :=
  match tied with
  | false => A.strict
  | true => A.tied

private theorem phaseChoice_val {D : Trial} {p q : Level} (A : ProtectedReuseChoiceV2 D p q)
    (tied : Bool) : (phaseChoice A tied).val = if tied then A.tied.val else A.strict.val := by
  cases tied <;> rfl

def energyEnvelope (D : Trial) (p q : Level) (w : ℝ) : ℝ :=
  (2 * signedMesh D) * (Real.sqrt (selfVariance D (freeQuantile D w)) *
    Real.sqrt (max (physicalThermalSquare D q) (physicalThermalSquare D p)))

private theorem mixedMoment_le_phaseEnvelope {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {p q : Level}
    (A : ProtectedReuseChoiceV2 D p q) (tied rankFirst : Bool)
    {B : ConnectedAppends D 4} (hB : (phaseChoice A tied).val = B)
    (u : B.FirstChoice) (v : B.SecondChoice u)
    (hu : u.coefficient D B.base.skeleton ≠ 0)
    (hv : v.coefficient D (u.apply B.first).after.skeleton ≠ 0)
    {name : ℕ} {w : ℝ}
    (hdraw : let X := B.summand u v
      X.history.testedOrigin (X.pair 2 3 (prefixSlot rankFirst)) = .drawn name w)
    (hclass : let X := B.summand u v
      componentClass (!tied) (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
        (if rankFirst then .prefix else .thermal) (if rankFirst then .thermal else .prefix) .whole = some 7) :
    let X := B.summand u v
    (name,w) ∈ namedCreationRanks B.base.nextMark u ++
        namedCreationRanks (u.apply B.first).after.nextMark v ∧
      |physicalComponentMoment (D := D) q X (if rankFirst then .prefix else .thermal)
        (if rankFirst then .thermal else .prefix) .whole| ≤ energyEnvelope D p q w := by
  subst B
  obtain ⟨hSlot, hb, _, _, hpay⟩ := classEightMixed_of_paid domain hρ (phaseChoice A tied) u v hu hv
    (!tied) rankFirst hdraw hclass
  refine ⟨hSlot, hpay.trans ?_⟩
  unfold energyEnvelope
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (ReservedClassSeven.endpointWidth_nonneg' D))
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rcases hb with hb | hb
  · rw [hb]
    exact le_max_left _ _
  · rw [hb]
    cases tied
    · exact le_max_right _ _
    · exact le_max_left _ _

theorem signedRankTerm_integral_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {selection : ProtectedReuseSelectionV2 D}
    {r : ℕ} (P : SignedDistinctRankTermV5 selection r 7) (π : Measure (Level × Level))
    (left : P.term.leftPart = if P.rankFirst then .prefix else .thermal)
    (right : P.term.rightPart = if P.rankFirst then .thermal else .prefix)
    (majorant : Integrable (fun z => |P.term.coefficient z| * energyEnvelope D z.1.1 z.1.2 (z.2 P.term.slot))
      (Marked.creationMeasure π D.s r P.term.occupied)) :
    |P.term.integral π| ≤
      ∫ z, |P.term.coefficient z| * energyEnvelope D z.1.1 z.1.2 (z.2 P.term.slot)
        ∂Marked.creationMeasure π D.s r P.term.occupied := by
  unfold SignedDistinctNativeTerm.integral
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le majorant
  refine .of_forall fun y => ?_
  by_cases h : y ∈ P.term.occupied
  · by_cases hCoeff : P.term.coefficient y = 0
    · simp [SignedDistinctNativeTerm.integrand, h, hCoeff]
    let z : P.term.occupied := ⟨y,h⟩
    let active := P.term.active y h
    let A := selection y.1.1 y.1.2 active.1 active.2.1 active.2.2
    have hB : (phaseChoice A P.term.tied).val = P.term.appends z := phaseChoice_val A P.term.tied
    have hMul : P.term.outside z * (P.term.moves z).coefficient ≠ 0 := by
      simpa only [SignedDistinctNativeTerm.coefficient, dite_eq_left h] using hCoeff
    obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hMul).2
    obtain ⟨name, horigin⟩ := P.rankMatches z
    have hDraw : (P.term.summand z).history.testedOrigin ((P.term.summand z).pair 2 3 (prefixSlot P.rankFirst)) =
        .drawn name (y.2 P.term.slot) := by
      cases hDir : P.rankFirst <;> simpa only [prefixSlot, ConnectedSummand.pair, hDir,
        Bool.false_eq_true, ite_false, ite_true] using horigin
    have hClass := (P.term.attached z).2.1
    rw [left, right] at hClass
    have hBound := (mixedMoment_le_phaseEnvelope domain hρ A P.term.tied P.rankFirst hB
      (P.term.first z) (P.term.second z) hu hv hDraw hClass).2
    rw [Real.norm_eq_abs]
    simp only [SignedDistinctNativeTerm.integrand, dite_eq_left h, left, right, abs_mul]
    exact mul_le_mul_of_nonneg_left hBound (abs_nonneg _)
  · simp [SignedDistinctNativeTerm.integrand, SignedDistinctNativeTerm.coefficient, h]

private theorem mixed_drawn_origin {strict rankFirst : Bool} {O Q : TestedOrigin}
    (hclass : componentClass strict O Q (if rankFirst then .prefix else .thermal)
      (if rankFirst then .thermal else .prefix) .whole = some (7 : Fin 13)) :
    ∃ name w, (if rankFirst then O else Q) = .drawn name w := by
  cases strict <;> cases rankFirst <;> cases O <;> cases Q <;> simp_all [componentClass]

theorem scheduledMixedCell_abs_le {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    (choices : SourceChoices D) (g : Marked.NativeSchedule.AllGeometry choices) (strict : Bool)
    (J : Marked.NativeSchedule.RowIndex choices (ThermalPhaseSchedule.phaseFamily strict))
    (y : J.occupied) (rankFirst : Bool)
    (hclass :
      let F := ThermalPhaseSchedule.phaseAppends choices g strict
      let A := ThermalPhaseSchedule.connected F y.val.1.1
      let u := (J.row g).firstMove y.val.1.1 y.val.1.2
      let v := (J.row g).secondMove y.val.1.1 y.val.1.2 y.val.2
      let X := A.summand u v
      componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
        (if rankFirst then .prefix else .thermal) (if rankFirst then .thermal else .prefix) .whole = some 7) :
    let x := y.val.1.1
    let A := ThermalPhaseSchedule.connected (ThermalPhaseSchedule.phaseAppends choices g strict) x
    let u := (J.row g).firstMove x y.val.1.2
    let v := (J.row g).secondMove x y.val.1.2 y.val.2
    let X := A.summand u v
    let names := namedCreationRanks A.base.nextMark u ++ namedCreationRanks (u.apply A.first).after.nextMark v
    let ranks := u.creationRanks ++ v.creationRanks
    ∃ (name : ℕ) (w : ℝ) (slot : ℕ), names[slot]? = some (name,w) ∧ ranks[slot]? = some w ∧
      X.history.testedOrigin (X.pair 2 3 (prefixSlot rankFirst)) = .drawn name w ∧
      |responseWeight D x.val * sourcePrefactor D true * ((J.row g).coefficient y.val *
        scalarSourceCumulant D X 0 1 * physicalComponentMoment (D := D) x.val.2 X
          (if rankFirst then .prefix else .thermal) (if rankFirst then .thermal else .prefix) .whole)| ≤
        (576 * 6) * |responseWeight D x.val * sourcePrefactor D true| * energyEnvelope D x.val.1 x.val.2 w := by
  intro x A u v X names ranks
  let P := ThermalPhaseSchedule.selection choices g x.val.1 x.val.2 x.property.1 x.property.2.1 x.property.2.2
  have hA : (phaseChoice P (!strict)).val = A := by
    rw [phaseChoice_val]
    cases strict
    · change P.tied.val = A
      exact ThermalPhaseSchedule.selection_appends choices g false x
    · change P.strict.val = A
      exact ThermalPhaseSchedule.selection_appends choices g true x
  have hp := J.lift_support y
  have hProd : (J.row g).coefficient y.val ≠ 0 := by
    rw [← J.flatten_lift y, J.row_coefficient_flatten g _ hp.1]
    exact hp.2.2
  obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hProd
  obtain ⟨name,w,hOrigin⟩ := mixed_drawn_origin hclass
  have hDraw : X.history.testedOrigin (X.pair 2 3 (prefixSlot rankFirst)) = .drawn name w := by
    cases rankFirst <;> exact hOrigin
  have hClass : componentClass (!(!strict)) (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
      (if rankFirst then .prefix else .thermal) (if rankFirst then .thermal else .prefix) .whole = some 7 := by
    cases strict <;> exact hclass
  obtain ⟨hName, hBound⟩ := mixedMoment_le_phaseEnvelope domain hρ P (!strict) rankFirst hA u v hu hv hDraw hClass
  obtain ⟨slot,hSlot⟩ := List.mem_iff_getElem?.mp hName
  have hRanks : names.map Prod.snd = ranks := by simp [names, ranks, namedCreationRanks_map]
  have hRawSlot : ranks[slot]? = some w := by
    rw [← hRanks, List.getElem?_map, hSlot]
    rfl
  let M : Marked.SourceMoves D 4 := ⟨A.base,A.first,u,A.second u,v⟩
  have hCoeff : |(J.row g).coefficient y.val| ≤ 576 := reservedSourceWeightBound M
  have scalar := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 domain.2.2
  have hScalar := ReservedClassSeven.scalarSourceCumulant_abs_six scalar X
  refine ⟨name,w,slot,hSlot,hRawSlot,hDraw,?_⟩
  rw [abs_mul, abs_mul ((J.row g).coefficient y.val * _), abs_mul ((J.row g).coefficient y.val)]
  calc
    _ ≤ |responseWeight D x.val * sourcePrefactor D true| * ((576 * 6) * energyEnvelope D x.val.1 x.val.2 w) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hCoeff hScalar (abs_nonneg _) (by norm_num)) hBound
          (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    _ = _ := by ring

end SKUpper.Route.DistinctMixedRow
