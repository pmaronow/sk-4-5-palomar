module
public import SKUpper.Assemblies.VI.ReservedIntactStemReadoutV1
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import all SKUpper.Assemblies.VI.ReservedClassSevenOverrunGeometryV4
import all SKUpper.Native.PhysicalSummandForkMarginals

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked

namespace SKUpper.Route

abbrev RawFixedJointRecord (D : Trial) := IntactStemRecord D × (Configuration D.N × Configuration D.N)

def rawFixedJointExterior (D : Trial) (a : ℝ) (q o : Level) (w : RawFixedJointRecord D) : ℝ :=
  let g := w.1.1.1.1
  let Bq := enteringSelf D q g w.1.1.1.2 - expectedSelfOverlap D q
  let Bo := enteringSelf D o g w.1.1.2 - expectedSelfOverlap D o
  centeredPairClip D q w.2.1 w.2.2 * Bo - reservedClip D q a Bq Bo

def rawFixedJointPayoff (D : Trial) (a : ℝ) (q o f : Level) (w : RawFixedJointRecord D) : ℝ × ℝ :=
  (rawFixedJointExterior D a q o w, enteringSelf D f w.1.1.1.1 w.1.2 - expectedSelfOverlap D f)

theorem measurable_rawFixedJointExterior (D : Trial) (a : ℝ) (q o : Level) :
    Measurable (rawFixedJointExterior D a q o) := by
  have hQ : Measurable (fun w : RawFixedJointRecord D =>
      enteringSelf D q w.1.1.1.1 w.1.1.1.2 - expectedSelfOverlap D q) :=
    ((measurable_enteringSelf_uncurry D q).comp measurable_fst.fst.fst).sub_const _
  have hO : Measurable (fun w : RawFixedJointRecord D =>
      enteringSelf D o w.1.1.1.1 w.1.1.2 - expectedSelfOverlap D o) :=
    ((measurable_enteringSelf_uncurry D o).comp
      (measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd)).sub_const _
  have hSpin : Measurable (fun w : RawFixedJointRecord D => centeredPairClip D q w.2.1 w.2.2) :=
    (measurable_of_finite (fun w : Configuration D.N × Configuration D.N =>
      centeredPairClip D q w.1 w.2)).comp measurable_snd
  unfold rawFixedJointExterior reservedClip clip
  let hW := (hQ.abs.const_mul 2).add_const a
  exact (hSpin.mul hO).sub (((measurable_const.max (measurable_const.min hQ)).mul
    (hW.neg.max (hW.min hO))).sub (hO.const_mul _))

theorem measurable_rawFixedJointPayoff (D : Trial) (a : ℝ) (q o f : Level) :
    Measurable (rawFixedJointPayoff D a q o f) :=
  (measurable_rawFixedJointExterior D a q o).prodMk
    (((measurable_enteringSelf_uncurry D f).comp
      (measurable_fst.fst.fst.fst.prodMk measurable_fst.snd)).sub_const _)

def rawFixedJointRead (D : Trial) {k : ℕ} (G : OriginalTree k) (stem left right : Fin k)
    (q o f : Level) (z : RawSample D.N G.tree) : RawFixedJointRecord D :=
  (intactStemRawRead D G stem q o f z, (spinAt (G.labels left) z.2, spinAt (G.labels right) z.2))

theorem measurable_rawFixedJointRead (D : Trial) {k : ℕ} (G : OriginalTree k) (stem left right : Fin k)
    (q o f : Level) : Measurable (rawFixedJointRead D G stem left right q o f) := by
  have hField (r : Level) : Measurable (fun z : RawSample D.N G.tree =>
      fieldAlong (physicalRow D) G.level G.tree (G.labels stem) 0 z.2 r) :=
    (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels stem) r).comp
      (measurable_const.prodMk measurable_snd)
  have hSpin (i : Fin k) : Measurable (fun z : RawSample D.N G.tree => spinAt (G.labels i) z.2) :=
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  exact (((measurable_fst.prodMk (hField q)).prodMk (hField o)).prodMk (hField f)).prodMk
    ((hSpin left).prodMk (hSpin right))

private def fixedJointObservation (D : Trial) {k : ℕ} (left right : Fin k)
    (z : ObservedTreeSample D.N k 3) : RawFixedJointRecord D :=
  ((((z.1,z.2.2 0),z.2.2 1),z.2.2 2),(z.2.1 left,z.2.1 right))

private theorem measurable_fixedJointObservation (D : Trial) {k : ℕ} (left right : Fin k) :
    Measurable (fixedJointObservation D left right) := by
  have hField (j : Fin 3) : Measurable (fun z : ObservedTreeSample D.N k 3 => z.2.2 j) :=
    (measurable_pi_apply j).comp measurable_snd.snd
  have hSpin (i : Fin k) : Measurable (fun z : ObservedTreeSample D.N k 3 => z.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  exact (((measurable_fst.prodMk (hField 0)).prodMk (hField 1)).prodMk (hField 2)).prodMk
    ((hSpin left).prodMk (hSpin right))

private def fixedJointMarks (q o f : Level) : Fin 3 → Level :=
  fun j => if j = 0 then q else if j = 1 then o else f

private theorem rawFixedJointRead_from_observation (D : Trial) {k : ℕ} (G : OriginalTree k)
    (stem left right : Fin k) (q o f : Level) :
    (observedTreeLaw (physicalRow D) G (fun _ => stem) (fixedJointMarks q o f)).map
      (fixedJointObservation D left right) =
    (rawLaw (physicalRow D) G.level G.tree).map (rawFixedJointRead D G stem left right q o f) := by
  let observe : RawSample D.N G.tree → ObservedTreeSample D.N k 3 := fun z =>
    (z.1,(fun i => spinAt (G.labels i) z.2), fun j => fieldAlong (physicalRow D) G.level G.tree
      (G.labels stem) 0 z.2 (fixedJointMarks q o f j))
  have hObs : Measurable observe := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk
      (Measurable.of_eval fun j => (measurable_fieldAlong (physicalRow D) G.level G.tree (G.labels stem)
        (fixedJointMarks q o f j)).comp (measurable_const.prodMk measurable_snd)))
  change (((rawLaw (physicalRow D) G.level G.tree).map observe).map
    (fixedJointObservation D left right)) = _
  rw [Measure.map_map (measurable_fixedJointObservation D left right) hObs]
  rfl

theorem rawFixedJointRead_append (D : Trial) {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (stem left right : Fin k) (q o f : Level) :
    (rawLaw (physicalRow D) A.after.original.level A.after.original.tree).map
      (rawFixedJointRead D A.after.original (A.keep.spin stem) (A.keep.spin left) (A.keep.spin right) q o f) =
    (rawLaw (physicalRow D) H.original.level H.original.tree).map
      (rawFixedJointRead D H.original stem left right q o f) := by
  let project : ObservedTreeSample D.N A.arity 3 → ObservedTreeSample D.N k 3 :=
    fun z => (z.1,z.2.1 ∘ A.keep.spin,z.2.2)
  have hProject : Measurable project := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_pi_apply (A.keep.spin i)).comp measurable_snd.fst).prodMk
      measurable_snd.snd)
  have hLaw := Marked.oldObservationLawV3 D.N k 3 (physicalRow D) (physicalSourceRow_admissible D) H A
    (fun _ => stem) (fixedJointMarks q o f)
  have h := congrArg (fun μ => μ.map (fixedJointObservation D left right)) hLaw
  change (((observedTreeLaw (physicalRow D) A.after.original (fun _ => A.keep.spin stem)
      (fixedJointMarks q o f)).map project).map (fixedJointObservation D left right)) =
    (observedTreeLaw (physicalRow D) H.original (fun _ => stem) (fixedJointMarks q o f)).map
      (fixedJointObservation D left right) at h
  rw [Measure.map_map (measurable_fixedJointObservation D left right) hProject] at h
  change (observedTreeLaw (physicalRow D) A.after.original (fun _ => A.keep.spin stem)
      (fixedJointMarks q o f)).map (fixedJointObservation D (A.keep.spin left) (A.keep.spin right)) = _ at h
  simpa only [rawFixedJointRead_from_observation] using h

set_option backward.isDefEq.respectTransparency false in

theorem selectedRawFixedJointPair_to_seed
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) (hPrefix : key.freshPart = .prefix)
    {y : key.Labels} (hy : y ∈ P.native.occupied)
    (hMeet : let M := P.native.source y; let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    (seed : OriginalTree 4) (hSeed : IsProtectedOriginal (if key.tied then y.1.2 else y.1.1) y.1.2 seed) :
    let o := reservedOriginalMeetV2 key (P.native.source y)
    let f := freeQuantile D (y.2 P.native.slot)
    (P.native.paying.testLaw y).map Prod.snd =
      (rawLaw (physicalRow D) seed.level seed.tree).map
        (rawFixedJointPayoff D a y.1.2 o f ∘ rawFixedJointRead D seed 0 2 3 y.1.2 o f) := by
  intro o f
  let M := P.native.source y
  let X := M.reservedSummand
  let G := X.history.original
  let O := if key.originalFirst then X.first else X.second
  let F := if key.originalFirst then X.second else X.first
  let old : Fin 3 := if key.originalFirst then 1 else 2
  let fresh : Fin 3 := if key.originalFirst then 2 else 1
  let q := y.1.2
  let read := rawFixedJointRead D G (X.original 0) (X.original 2) (X.original 3) q o f
  let seedRead := rawFixedJointRead D seed 0 2 3 q o f
  let payoff := rawFixedJointPayoff D a q o f
  have hPayoff : Measurable payoff := measurable_rawFixedJointPayoff D a q o f
  have hRead : Measurable read := measurable_rawFixedJointRead D G _ _ _ q o f
  have hSeedRead : Measurable seedRead := measurable_rawFixedJointRead D seed 0 2 3 q o f
  obtain ⟨_, hOld, hProtected⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P hy
  obtain ⟨_, hQ, _, hF⟩ := reservedPairedPiece_namedThermalLevelsV4 P hy
  change pairMeet G (X.original 2, X.original 3) = q at hQ
  change pairMeet G F = f at hF
  have hFresh : f ≤ pairMeet G (F.1, X.original 0) := by
    change min (pairMeet G F) (pairMeet G (X.original 0, F.1)) = pairMeet G F at hMeet
    have h := min_eq_left_iff.mp hMeet
    change pairMeet G F ≤ meetLevel G.level (G.labels (X.original 0)) (G.labels F.1) at h
    rw [hF, meetLevel_commV3 G.level G.tree] at h
    exact h
  have hOldPath : reservedSourcePath M old = O.1 := by
    cases h : key.originalFirst <;> simp [reservedSourcePath, old, O, X, h]
  have hOldMark : reservedSourceMark M old = o := by
    cases h : key.originalFirst <;> simp [reservedSourceMark, M, old, o, reservedOriginalMeetV2, h]
  have hFreshPath : reservedSourcePath M fresh = F.1 := by
    cases h : key.originalFirst <;> simp [reservedSourcePath, fresh, F, X, h]
  have hFreshMark : reservedSourceMark M fresh = f := by
    rw [← hF]
    cases h : key.originalFirst <;> simp [reservedSourceMark, fresh, F, G, X, h]
  have hReadPay : Prod.snd ∘ (P.native.test y ∘ P.native.finiteRead y) = payoff ∘ read := by
    funext z
    change (P.native.test y (P.native.finiteRead y z)).2 = payoff (read z)
    rw [show (P.native.test y (P.native.finiteRead y z)).2 =
      reservedReplacementPair q a X key.originalFirst key.freshPart true (P.native.nativeRead y z)
        from P.tests y hy (P.native.nativeRead y z)]
    let field := fieldAlong (physicalRow D) G.level G.tree (G.labels (X.original 0)) 0 z.2
    have hField (j : Fin 3) : (P.native.nativeRead y z).2.2 j =
        fieldAlong (physicalRow D) G.level G.tree (G.labels (reservedSourcePath M j)) 0 z.2
          (reservedSourceMark M j) := by
      change fieldAlong (physicalRow D) G.level G.tree (G.labels ((P.native.draw y ∘ P.native.path) j))
        0 z.2 ((P.native.mark y) j) = _
      rw [P.paths y hy, P.marks y hy]
    have agree (j : Fin X.arity) (r : Level) (hr : r ≤ pairMeet G (j, X.original 0)) :
        fieldAlong (physicalRow D) G.level G.tree (G.labels j) 0 z.2 r = field r :=
      fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree
        (G.labels j) (G.labels (X.original 0)) 0 z.2 r hr
    have eQ : (P.native.nativeRead y z).2.2 0 = field q := by
      rw [hField, show reservedSourcePath M 0 = X.original 2 by rfl,
        show reservedSourceMark M 0 = pairMeet G (X.original 2, X.original 3) by rfl, hQ]
      exact agree (X.original 2) q hProtected
    have eO : (P.native.nativeRead y z).2.2 old = field o := by
      rw [hField, hOldPath, hOldMark]
      exact agree O.1 o hOld
    have eF : (P.native.nativeRead y z).2.2 fresh = field f := by
      rw [hField, hFreshPath, hFreshMark]
      exact agree F.1 f hFresh
    have hOldLevel : pairMeet G O = o := rfl
    cases h : key.originalFirst <;> simp [old, fresh, h] at eO eF <;>
      simp [O,F,h] at hOldLevel hF <;>
      simp [reservedReplacementPair, reservedWholeSlot, physicalProtectedPart, protectedValue,
        physicalPairPart, eQ, eO, eF, rawFixedJointPayoff, rawFixedJointExterior,
        read, payoff, rawFixedJointRead, intactStemRawRead, G, field, hOldLevel, hF, hPrefix]
      <;> simp [Marked.NativeSourcePieceV2.nativeRead, G] <;> exact Or.inl rfl
  have hSeedLaw : (rawLaw (physicalRow D) G.level G.tree).map read =
      (rawLaw (physicalRow D) seed.level seed.tree).map seedRead := by
    obtain ⟨A, u, v, hM⟩ := reservedPairedMoves_from_phasePacketV4 paired (P.moves_eq y hy)
    let U := u.apply A.val.first
    let V := v.apply (A.val.second u)
    have hRaw : (rawLaw (physicalRow D) G.level G.tree).map read =
        (rawLaw (physicalRow D) V.after.original.level V.after.original.tree).map
          (rawFixedJointRead D V.after.original (V.keep.spin (U.keep.spin 0))
            (V.keep.spin (U.keep.spin 2)) (V.keep.spin (U.keep.spin 3)) q o f) := by
      change (let X := (P.native.source y).reservedSummand
        (rawLaw (physicalRow D) X.history.original.level X.history.original.tree).map
          (rawFixedJointRead D X.history.original (X.original 0) (X.original 2) (X.original 3) q o f)) = _
      rw [hM]
      rfl
    rw [hRaw, rawFixedJointRead_append D V, rawFixedJointRead_append D U]
    have hEq : A.val.base.original = seed := by
      obtain ⟨_, he⟩ := A.property.1
      obtain ⟨_, hseed⟩ := hSeed
      rw [he, hseed]
    rw [hEq]
  rw [← P.native.finiteTest_law hy,
    Measure.map_map measurable_snd ((P.native.testMeasurable y hy).comp (P.native.measurable_finiteRead y)),
    hReadPay]
  change (rawLaw (physicalRow D) G.level G.tree).map (payoff ∘ read) =
    (rawLaw (physicalRow D) seed.level seed.tree).map (payoff ∘ seedRead)
  rw [← Measure.map_map hPayoff hRead, hSeedLaw, Measure.map_map hPayoff hSeedRead]

end SKUpper.Route
