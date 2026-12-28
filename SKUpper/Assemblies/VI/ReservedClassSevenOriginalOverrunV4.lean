module
public import SKUpper.Assemblies.VI.ReservedClassSevenOverrunGeometryV4
public import SKUpper.Assemblies.VI.ReservedClassSevenOverrunRowV4
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import all SKUpper.Assemblies.VI.ReservedClassSevenOverrunGeometryV4
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper SKUpper.Marked
namespace SKUpper

private def jointPrefixReadV4 (D : Trial) {k : ℕ} (G : OriginalTree k)
    (a b : Fin k) (q r : Level) (z : RawSample D.N G.tree) : ReservedPrefixRecordV4 D :=
  ((z.1, fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 z.2 q),
    fieldAlong (physicalRow D) G.level G.tree (G.labels b) 0 z.2 r)

private def prefixProjectionV4 {N k l : ℕ} (s₁ s₂ : Fin l)
    (z : ObservedTreeSample N k l) : (Couplings N × (Fin N → ℝ)) × (Fin N → ℝ) :=
  ((z.1, z.2.2 s₁), z.2.2 s₂)

private theorem prefixProjection_measurableV4 {N k l : ℕ} (s₁ s₂ : Fin l) :
    Measurable (prefixProjectionV4 (N := N) (k := k) s₁ s₂) :=
  (measurable_fst.prodMk ((measurable_pi_apply s₁).comp measurable_snd.snd)).prodMk
    ((measurable_pi_apply s₂).comp measurable_snd.snd)

private theorem observedPrefixMap_eqV4 (D : Trial) {k l : ℕ} (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) (s₁ s₂ : Fin l) :
    (observedTreeLaw (physicalRow D) G path mark).map (prefixProjectionV4 s₁ s₂) =
      (rawLaw (physicalRow D) G.level G.tree).map
        (jointPrefixReadV4 D G (path s₁) (path s₂) (mark s₁) (mark s₂)) := by
  let observe : RawSample D.N G.tree → ObservedTreeSample D.N k l := fun z =>
    (z.1, (fun i => spinAt (G.labels i) z.2),
      (fun i => fieldAlong (physicalRow D) G.level G.tree (G.labels (path i)) 0 z.2 (mark i)))
  have hobs : Measurable observe := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk
      (Measurable.of_eval fun i => (measurable_fieldAlong (physicalRow D) G.level G.tree
        (G.labels (path i)) (mark i)).comp (measurable_const.prodMk measurable_snd)))
  change ((rawLaw (physicalRow D) G.level G.tree).map observe).map (prefixProjectionV4 s₁ s₂) = _
  rw [Measure.map_map (prefixProjection_measurableV4 s₁ s₂) hobs]
  rfl

private theorem appendPrefixMap_eqV4 (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (a b : Fin k) (q r : Level) :
    (rawLaw (physicalRow D) A.after.original.level A.after.original.tree).map
      (jointPrefixReadV4 D A.after.original (A.keep.spin a) (A.keep.spin b) q r) =
      (rawLaw (physicalRow D) H.original.level H.original.tree).map
        (jointPrefixReadV4 D H.original a b q r) := by
  let path : Fin 2 → Fin k := fun i => if i = 0 then a else b
  let mark : Fin 2 → Level := fun i => if i = 0 then q else r
  let oldRead : ObservedTreeSample D.N A.arity 2 → ObservedTreeSample D.N k 2 :=
    fun z => (z.1, z.2.1 ∘ A.keep.spin, z.2.2)
  have hOldRead : Measurable oldRead :=
    measurable_fst.prodMk ((Measurable.of_eval fun i =>
      (measurable_pi_apply (A.keep.spin i)).comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hLaw := Marked.oldObservationLawV3 D.N k 2 (physicalRow D) (physicalSourceRow_admissible D) H A path mark
  have h := congrArg (fun μ => μ.map (prefixProjectionV4 0 1)) hLaw
  change (((observedTreeLaw (physicalRow D) A.after.original (A.keep.spin ∘ path) mark).map
    oldRead).map (prefixProjectionV4 0 1)) =
    (observedTreeLaw (physicalRow D) H.original path mark).map (prefixProjectionV4 0 1) at h
  rw [Measure.map_map (prefixProjection_measurableV4 0 1) hOldRead] at h
  change (observedTreeLaw (physicalRow D) A.after.original (A.keep.spin ∘ path) mark).map
    (prefixProjectionV4 0 1) = _ at h
  rw [observedPrefixMap_eqV4, observedPrefixMap_eqV4] at h
  simpa [path, mark] using h

private theorem reservedPairedPiece_prefixLawV4 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key) {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let X := (P.native.source y).reservedSummand
    let G := X.history.original
    let ab := if key.originalFirst then X.first else X.second
    let j : Fin 3 := if key.originalFirst then 1 else 2
    let r := pairMeet G ab
    (physicalSummandLaw D X 2 3).map (prefixProjectionV4 0 j) = reservedPrefixRowLawV4 D y.1.2 r := by
  intro X G ab j r
  obtain ⟨hr, hAncestor, hProtected⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hy
  obtain ⟨_, hq, _, _⟩ := reservedPairedPiece_namedThermalLevelsV4 P hy
  let path : Fin 3 → Fin X.arity := fun i => if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i => if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  have hq' : mark 0 = y.1.2 := by simpa only [mark, ite_true] using hq
  have hp : path j = ab.1 := by
    cases h : key.originalFirst <;> simp [path, j, ab, h]
  have hm : mark j = r := by
    cases h : key.originalFirst <;> simp [mark, j, r, ab, h]
  change (observedTreeLaw (physicalRow D) G path mark).map (prefixProjectionV4 0 j) = _
  rw [observedPrefixMap_eqV4, hp, hq', hm]
  change (rawLaw (physicalRow D) G.level G.tree).map (jointPrefixReadV4 D G (X.original 2) ab.1 y.1.2 r) = _
  have hNamed : jointPrefixReadV4 D G (X.original 2) ab.1 y.1.2 r =
      jointPrefixReadV4 D G (X.original 0) (X.original 0) y.1.2 r := by
    funext z
    exact Prod.ext (Prod.ext rfl (fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
      (G.labels (X.original 2)) (G.labels (X.original 0)) 0 z.2 y.1.2 hProtected))
      (fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
        (G.labels ab.1) (G.labels (X.original 0)) 0 z.2 r hAncestor)
  rw [hNamed]
  obtain ⟨A,u,v,he⟩ := reservedPairedMoves_from_phasePacketV4 paired (P.moves_eq y hy)
  have hAt : r = y.1.2 ∨ r = (if key.tied then y.1.2 else y.1.1) := by
    rcases hr with hr | ⟨ht,hr⟩
    · exact Or.inl hr
    · exact Or.inr (hr.trans (ite_eq_right (by simp [ht])).symm)
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have law : (rawLaw (physicalRow D) G.level G.tree).map
      (jointPrefixReadV4 D G (X.original 0) (X.original 0) y.1.2 r) =
      (rawLaw (physicalRow D) V.after.original.level V.after.original.tree).map
        (jointPrefixReadV4 D V.after.original (V.keep.spin (U.keep.spin 0))
          (V.keep.spin (U.keep.spin 0)) y.1.2 r) := by
    change (let X := (P.native.source y).reservedSummand
      (rawLaw (physicalRow D) X.history.original.level X.history.original.tree).map
        (jointPrefixReadV4 D X.history.original (X.original 0) (X.original 0) y.1.2 r)) = _
    rw [he]
    rfl
  rw [law, appendPrefixMap_eqV4 D V, appendPrefixMap_eqV4 D U]
  exact reservedProtectedRow_prefixRead_map_eqV4 D A.property.1 hAt

theorem reservedPairedPiece_originalOverrunSquare_leV4 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag) {π : Measure (Level × Level)}
    {a : ℝ} (ha : 0 ≤ a) {rawError : Bool} {precision : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π precision rawError paired key)
    {y : key.Labels} (hy : y ∈ P.native.occupied) :
    let X := (P.native.source y).reservedSummand
    (∫ x, (reservedOriginalOverrunReadV4 (D := D) y.1.2 a X key.originalFirst x)^2
      ∂physicalSummandLaw D X 2 3) ≤ (reservedOverrunNorm D a y.1)^2 := by
  intro X
  let G := X.history.original
  let ab := if key.originalFirst then X.first else X.second
  let j : Fin 3 := if key.originalFirst then 1 else 2
  let r := pairMeet G ab
  let q := y.1.2
  obtain ⟨hr, _, _⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hy
  have hqr : q ≤ r := by
    rcases hr with hr | ⟨_,hr⟩
    · change r = q at hr
      rw [hr]
    · change r = y.1.1 at hr
      rw [hr]
      exact (paired.ordered _ (P.occupied_subset hy).1).2.1.le
  let F : ReservedPrefixRecordV4 D → ℝ := fun z =>
    (max 0 (|enteringSelf D r z.1.1 z.2 - expectedSelfOverlap D r| -
      2 * |enteringSelf D q z.1.1 z.1.2 - expectedSelfOverlap D q| - a))^2
  have hLater : Measurable (fun z : ReservedPrefixRecordV4 D =>
      enteringSelf D r z.1.1 z.2 - expectedSelfOverlap D r) :=
    ((measurable_enteringSelf_uncurry D r).comp (measurable_fst.fst.prodMk measurable_snd)).sub_const _
  have hEarlier : Measurable (fun z : ReservedPrefixRecordV4 D =>
      enteringSelf D q z.1.1 z.1.2 - expectedSelfOverlap D q) :=
    ((measurable_enteringSelf_uncurry D q).comp measurable_fst).sub_const _
  have hF : Measurable F :=
    (measurable_const.max ((hLater.abs.sub (hEarlier.abs.const_mul 2)).sub_const a)).pow_const 2
  change (∫ x, F (prefixProjectionV4 0 j x) ∂physicalSummandLaw D X 2 3) ≤ _
  rw [← integral_map (prefixProjection_measurableV4 0 j).aemeasurable hF.aestronglyMeasurable]
  rw [reservedPairedPiece_prefixLawV4 P hy, ← reservedPrefixReadPhysical_map_eqV4 domain hqr,
    integral_map (reservedPrefixReadPhysical_measurableV4 D q r).aemeasurable hF.aestronglyMeasurable]
  have he (x : Sample D) : F (reservedPrefixReadPhysicalV4 D q r x) =
      (max 0 (|centeredSelf D r x| - 2 * |centeredSelf D q x| - a))^2 := by
    have later := enteringSelf_physicalLawForkEntrance D r x
    have earlier := enteringSelf_physicalLawForkEntrance D q x
    simp only [F, reservedPrefixReadPhysicalV4]
    rw [show (physicalLawForkEntrance D q x).1 = (physicalLawForkEntrance D r x).1 from rfl,
      later]
    rw [show (physicalLawForkEntrance D r x).1 = (physicalLawForkEntrance D q x).1 from rfl,
      earlier]
    rfl
  simp_rw [he]
  rcases hr with hr | ⟨_,hr⟩
  · change r = q at hr
    rw [hr]
    have hz (x : Sample D) : (max 0 (|centeredSelf D q x| - 2 * |centeredSelf D q x| - a))^2 = 0 := by
      rw [max_eq_left (by linarith [abs_nonneg (centeredSelf D q x)]), zero_pow (by decide)]
    simp_rw [hz, integral_zero]
    exact sq_nonneg _
  · change r = y.1.1 at hr
    rw [hr]
    unfold reservedOverrunNorm
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem reservedRawThermalPiece_price_le_physicalVariationV4 (rows : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    (thermal : key.freshPart = .thermal) (ha : signedMesh D ≤ a)
    (measured : Measurable (fun z : (Level × Level) × Level =>
      reservedRawThermalExteriorEnvelopeV4 D a z.1 * Real.sqrt (physicalThermalSquare D z.2)))
    (integrable : Integrable (fun z : (Level × Level) × Level =>
      reservedRawThermalExteriorEnvelopeV4 D a z.1 * Real.sqrt (physicalThermalSquare D z.2))
      (reservedRawThermalJointVariationV4 P)) :
    |P.price| ≤ ∫ z, reservedRawThermalExteriorEnvelopeV4 D a z.1 * Real.sqrt (physicalThermalSquare D z.2)
      ∂reservedRawThermalJointVariationV4 P := by
  have nonneg : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact reservedRawThermalPiece_abs_le_physicalVariationV4 rows domain P thermal ha
    (fun _ hy => reservedPairedPiece_originalOverrunSquare_leV4 domain (nonneg.trans ha) P hy)
    measured integrable

end SKUpper
