module
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
public import SKUpper.Assemblies.VI.ReservedClassSevenRawThermalV4
public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.CrossedReuseRanks

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
namespace SKUpper

private theorem sourceTest_time_posV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) : 0 < D.ρ := by
  have htag := domain.2.2.2.2
  cases tag with
  | ordinary => exact htag.2.1
  | hard =>
    obtain ⟨_, _, μ, _, _, hp⟩ := htag
    exact hp.1
  | middle =>
    obtain ⟨_, _, _, μ, _, hp⟩ := htag
    exact hp.1

theorem reservedProtectedThermalSquare_eqV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H)
    (distinct : X.original 2 ≠ X.original 3)
    (meet : pairMeet X.history.original (X.original 2,X.original 3) = q) :
    (∫ y, (reservedProtectedThermalReadV4 (D := D) q X y)^2
      ∂physicalSummandLaw D X 2 3) = physicalThermalSquare D q := by
  have h := physicalSummand_thermalSquare_eqV6 domain (sourceTest_time_posV4 domain) X 2 3 0 distinct
  change (∫ y, (reservedProtectedThermalReadV4 (D := D)
    (pairMeet X.history.original (X.original 2,X.original 3)) X y)^2
    ∂physicalSummandLaw D X 2 3) =
      physicalThermalSquare D (pairMeet X.history.original (X.original 2,X.original 3)) at h
  rwa [meet] at h

theorem reservedFreshThermalSquare_eqV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {H : HistoryTree 4} (X : ConnectedSummand H)
    (originalFirst : Bool) (distinct : let pair := if originalFirst then X.second else X.first
      pair.1 ≠ pair.2) :
    (∫ y, (reservedClassSevenFreshV2 (D := D) X originalFirst .thermal y)^2 ∂physicalSummandLaw D X 2 3) =
      physicalThermalSquare D (pairMeet X.history.original (if originalFirst then X.second else X.first)) := by
  cases originalFirst
  · exact physicalSummand_thermalSquare_eqV6 domain (sourceTest_time_posV4 domain) X 2 3 1 distinct
  · exact physicalSummand_thermalSquare_eqV6 domain (sourceTest_time_posV4 domain) X 2 3 2 distinct

private theorem legalMove_of_coefficient_neV4 {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    (u : WithinMove v k) (nonzero : u.coefficient D T ≠ 0) : legalMove D T u := by
  classical
  have address (b : AddressChoice v) (h : addressCoefficient D T b ≠ 0) : legalChoice D T b := by
    by_contra hn
    exact h (by simp [addressCoefficient, hn])
  cases u with
  | oldPair i j hij => trivial
  | oldFresh i b =>
    apply address
    intro h
    exact nonzero (by simp [WithinMove.coefficient, h])
  | separate b c =>
    exact ⟨address b fun h => nonzero (by simp [WithinMove.coefficient, h]),
      address c fun h => nonzero (by simp [WithinMove.coefficient, h])⟩
  | same b =>
    apply address
    intro h
    exact nonzero (by simp [WithinMove.coefficient, h])
  | branch b w =>
    have hr : w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T b).2 < freeQuantile D w := by
      by_contra hn
      exact nonzero (by rw [WithinMove.coefficient, ite_eq_right hn])
    refine ⟨address b ?_, hr⟩
    intro hb
    exact nonzero (by simp [WithinMove.coefficient, hb])

private theorem protectedPacket_no_rank_marksV4 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (m : HistoryMark A.val.base.vertices)
    (hm : m ∈ A.val.base.marks) (w : ℝ) (hw : m.rank = some w) : False := by
  have hn := A.val.base.marksBelow m hm
  rw [A.property.2.2.2] at hn
  have hn' : m.name = 0 ∨ m.name = 1 := by omega
  obtain ⟨a, ha, haName, haRank, _⟩ := A.property.2.1
  obtain ⟨b, hb, hbName, hbRank, _⟩ := A.property.2.2.1
  rcases hn' with h₀ | h₁
  · rw [A.val.base.marksNamed m hm a ha (h₀.trans haName.symm), haRank] at hw
    cases hw
  · rw [A.val.base.marksNamed m hm b hb (h₁.trans hbName.symm), hbRank] at hw
    cases hw

private theorem protectedPacket_pairMeet_drawnV4 {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : legalMove D A.val.base.skeleton u)
    (hv : legalMove D (u.apply A.val.first).after.skeleton v)
    (originalFirst : Bool) {name : ℕ} {w : ℝ}
    (drawn : let X := A.val.summand u v
      X.history.testedOrigin (if originalFirst then X.second else X.first) = .drawn name w) :
    let X := A.val.summand u v
    pairMeet X.history.original (if originalFirst then X.second else X.first) = freeQuantile D w := by
  let X := A.val.summand u v
  let ab := if originalFirst then X.second else X.first
  change X.history.testedOrigin ab = .drawn name w at drawn
  obtain ⟨m, hm, _, hmr, hmv⟩ := testedOrigin_mark drawn
  change pairMeet X.history.original ab = _
  rw [← testedVertex_level, ← hmv]
  rcases append_rank_level_mem (A.val.secondGeometry u) v hv hm hmr with ⟨m', hm', hr, hl⟩ | ⟨_, hl⟩
  · rcases append_rank_level_mem A.val.firstGeometry u hu hm' hr with ⟨o, ho, hr', _⟩ | ⟨_, hl'⟩
    · exact (protectedPacket_no_rank_marksV4 A o ho w hr').elim
    · exact hl.trans hl'
  · exact hl

private theorem reservedPairedMoves_from_packetV4 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) {key : ReservedSourceKeyV2}
    {y : key.Labels} {M : Marked.SourceMoves D 4}
    (moves : paired.moves key y = some M) :
    ∃ (p : Level) (A : protectedAppendsChoice D p y.1.2) (u : A.val.FirstChoice) (v : A.val.SecondChoice u),
      M = ⟨A.val.base, A.val.first, u, A.val.second u, v⟩ := by
  classical
  unfold ReservedPairedAppendsV3.moves at moves
  split at moves
  · rename_i hz
    let z : exterior := ⟨y.1,hz⟩
    let A := paired.appends key.tied z
    let ranks := List.ofFn y.2
    change (do
      let u ← key.first.read (v := A.base.vertices) (k := 4) ranks
      let v ← key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
        (ranks.drop key.first.rankCount)
      return (⟨A.base,A.first,u,A.second u,v⟩ : Marked.SourceMoves D 4)) = some M at moves
    cases hu : key.first.read (v := A.base.vertices) (k := 4) ranks with
    | none => simp [hu] at moves
    | some u =>
      cases hv : key.second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
          (ranks.drop key.first.rankCount) with
      | none => simp [hu,hv] at moves
      | some v =>
        have he : M = (⟨A.base,A.first,u,A.second u,v⟩ : Marked.SourceMoves D 4) := by
          simpa [hu,hv,eq_comm] using moves
        let picks (B : ConnectedAppends D 4) := ∃ (b : B.FirstChoice) (c : B.SecondChoice b),
          M = (⟨B.base,B.first,b,B.second b,c⟩ : Marked.SourceMoves D 4)
        have chosen : picks A := ⟨u,v,he⟩
        cases ht : key.tied
        · have hA : A = (paired.strict z).val := by simp [A, ReservedPairedAppendsV3.appends, ht]
          obtain ⟨b,c,h⟩ : picks (paired.strict z).val := hA ▸ chosen
          exact ⟨y.1.1, paired.strict z, b, c, h⟩
        · have hA : A = (paired.tied z).val := by simp [A, ReservedPairedAppendsV3.appends, ht]
          obtain ⟨b,c,h⟩ : picks (paired.tied z).val := hA ▸ chosen
          exact ⟨y.1.2, paired.tied z, b, c, h⟩
  · simp at moves

theorem reservedPairedPiece_namedThermalLevelsV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let X := (P.native.source y).reservedSummand
    let fresh := if key.originalFirst then X.second else X.first
    X.original 2 ≠ X.original 3 ∧ pairMeet X.history.original (X.original 2, X.original 3) = y.1.2 ∧
    fresh.1 ≠ fresh.2 ∧ pairMeet X.history.original fresh = freeQuantile D (y.2 P.native.slot) := by
  obtain ⟨p, A, u, v, he⟩ := reservedPairedMoves_from_packetV4 paired (P.moves_eq y hy)
  obtain ⟨_, M, hM, nonzero, _⟩ := P.occupied_subset hy
  have hM' : M = P.native.source y := Option.some.inj (hM.symm.trans (P.moves_eq y hy))
  subst M
  have hCoefficient : (P.native.source y).coefficient ≠ 0 :=
    fun e => nonzero (by rw [e, mul_zero])
  obtain ⟨name, _, drawn⟩ := P.payingSlot y hy
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have hCoeff :
      u.coefficient D A.val.base.skeleton * v.coefficient D U.after.skeleton ≠ 0 := by
    rw [he] at hCoefficient
    exact hCoefficient
  have hu : legalMove D A.val.base.skeleton u :=
    legalMove_of_coefficient_neV4 u (fun h => hCoeff (by rw [h, zero_mul]))
  have hv : legalMove D U.after.skeleton v :=
    legalMove_of_coefficient_neV4 v (fun h => hCoeff (by rw [h, mul_zero]))
  have hDraw : let X := A.val.summand u v
      X.history.testedOrigin (if key.originalFirst then X.second else X.first) =
        .drawn name (y.2 P.native.slot) := by
    rw [he] at drawn
    exact drawn
  dsimp only
  rw [he]
  change let X := A.val.summand u v
    let fresh := if key.originalFirst then X.second else X.first
    X.original 2 ≠ X.original 3 ∧ pairMeet X.history.original (X.original 2, X.original 3) = y.1.2 ∧
    fresh.1 ≠ fresh.2 ∧ pairMeet X.history.original fresh = freeQuantile D (y.2 P.native.slot)
  refine ⟨V.keep.spin_injective.ne (U.keep.spin_injective.ne (by decide)), protectedAppend_pairMeet A u v,
    ?_, protectedPacket_pairMeet_drawnV4 A u v hu hv key.originalFirst hDraw⟩
  cases key.originalFirst
  · exact V.keep.spin_injective.ne U.distinct
  · exact V.distinct

theorem reservedPairedPiece_thermalSquares_eqV4 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a rawError paired key)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let X := (P.native.source y).reservedSummand
    (∫ x, (reservedProtectedThermalReadV4 (D := D) y.1.2 X x)^2
      ∂physicalSummandLaw D X 2 3) = physicalThermalSquare D y.1.2 ∧
    (∫ x, (reservedClassSevenFreshV2 (D := D) X key.originalFirst .thermal x)^2
      ∂physicalSummandLaw D X 2 3) = physicalThermalSquare D (freeQuantile D (y.2 P.native.slot)) := by
  dsimp only
  obtain ⟨pd, pm, fd, fm⟩ := reservedPairedPiece_namedThermalLevelsV4 P hy
  exact ⟨reservedProtectedThermalSquare_eqV4 domain _ _ pd pm,
    (reservedFreshThermalSquare_eqV4 domain _ _ fd).trans
      (congrArg (physicalThermalSquare D) fm)⟩

theorem reservedRawThermalPiece_abs_le_physicalVariationV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    (thermal : key.freshPart = .thermal) (ha : signedMesh D ≤ a)
    (overrun : ∀ y ∈ P.native.occupied,
      let X := (P.native.source y).reservedSummand
      (∫ x, (reservedOriginalOverrunReadV4 (D := D) y.1.2 a X key.originalFirst x)^2
        ∂physicalSummandLaw D X 2 3) ≤ (reservedOverrunNorm D a y.1)^2)
    (measured : Measurable (fun z : (Level × Level) × Level =>
      reservedRawThermalExteriorEnvelopeV4 D a z.1 * Real.sqrt (physicalThermalSquare D z.2)))
    (integrable : Integrable (fun z : (Level × Level) × Level =>
      reservedRawThermalExteriorEnvelopeV4 D a z.1 * Real.sqrt (physicalThermalSquare D z.2))
      (reservedRawThermalJointVariationV4 P)) :
    |P.price| ≤ ∫ z, reservedRawThermalExteriorEnvelopeV4 D a z.1 * Real.sqrt (physicalThermalSquare D z.2)
      ∂reservedRawThermalJointVariationV4 P := by
  apply reservedRawThermalPiece_abs_le_jointVariationV4 rows P thermal ha
    (F := fun q => Real.sqrt (physicalThermalSquare D q)) (measured := measured) (integrable := integrable)
  · intro y hy
    exact ⟨(reservedPairedPiece_thermalSquares_eqV4 domain P hy).1.le, overrun y hy⟩
  · intro y hy
    exact (congrArg Real.sqrt (reservedPairedPiece_thermalSquares_eqV4 domain P hy).2).le

end SKUpper
