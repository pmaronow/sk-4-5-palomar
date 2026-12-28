module
public import SKUpper.Assemblies.VI.ReservedSelectedUnusedThermalStratumV1
public import SKUpper.Assemblies.VI.ReservedSelectedNativeMeetBorelV1
import all SKUpper.Assemblies.VI.ReservedSelectedNativeMeetBorelV1
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon

namespace SKUpper.Route

open Marked.NativeSchedule

def thermalTestFieldCanRetain {k : ℕ} (G : OriginalTree k) (fresh used : Fin k × Fin k) : Prop :=
  let q := pairMeet G fresh
  pairMeet G used ≤ q ∨
    (used.1 ≠ fresh.1 ∧ used.1 ≠ fresh.2 ∧
      pairMeet G (used.1,fresh.1) ≤ q ∧ pairMeet G (used.1,fresh.2) ≤ q)

theorem unusedThermalFields_iff_twoPairs {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) :
    let X := M.reservedSummand
    let G := X.history.original
    let fresh := if key.originalFirst then X.second else X.first
    let old := if key.originalFirst then X.first else X.second
    ReservedUnusedThermalFields key M ↔
      thermalTestFieldCanRetain G fresh (X.original 2,X.original 3) ∧ thermalTestFieldCanRetain G fresh old := by
  intro X G fresh old
  let j₀ : Fin 3 := if key.originalFirst then 1 else 2
  have hp : reservedSourcePath M j₀ = old.1 := by
    cases h : key.originalFirst <;> simp [h,j₀,old,reservedSourcePath] <;> rfl
  have hm : reservedSourceMark M j₀ = pairMeet G old := by
    cases h : key.originalFirst <;> simp [h,j₀,old,G,X,reservedSourceMark]
  have hNative : let q := pairMeet G fresh
      (reservedSourceMark M j₀ ≤ q ∨ (reservedSourcePath M j₀ ≠ fresh.1 ∧
        reservedSourcePath M j₀ ≠ fresh.2 ∧ pairMeet G (reservedSourcePath M j₀,fresh.1) ≤ q ∧
        pairMeet G (reservedSourcePath M j₀,fresh.2) ≤ q)) ↔ thermalTestFieldCanRetain G fresh old := by
    dsimp only
    rw [hm,hp]
    rfl
  constructor
  · intro h
    exact ⟨h 0 (Or.inl rfl),hNative.mp (h j₀ (Or.inr rfl))⟩
  · rintro ⟨h₁,h₂⟩ j (rfl | hj)
    · exact h₁
    · change j = j₀ at hj
      subst j
      exact hNative.mpr h₂

private theorem thermalTestFieldCanRetain_of_cast {k l : ℕ} (e : k = l)
    {G : OriginalTree k} {H : OriginalTree l} (eq : cast (congrArg OriginalTree e) G = H)
    (f u : Fin k × Fin k) (f' u' : Fin l × Fin l)
    (hf : (Fin.cast e f.1,Fin.cast e f.2) = f')
    (hu : (Fin.cast e u.1,Fin.cast e u.2) = u') :
    thermalTestFieldCanRetain G f u ↔ thermalTestFieldCanRetain H f' u' := by
  subst l
  have hg : G = H := eq
  have ef : f = f' := by simpa using hf
  have eu : u = u' := by simpa using hu
  rw [hg,ef,eu]

private theorem thermalTestFieldCanRetain_shiftOriginal {k : ℕ} (G : OriginalTree k)
    (e : Level ≃o Level) (f u : Fin k × Fin k) :
    thermalTestFieldCanRetain (shiftOriginal G e) f u ↔ thermalTestFieldCanRetain G f u := by
  simp only [thermalTestFieldCanRetain,pairMeet,meetLevel,shiftOriginal,Function.comp_apply,OrderIso.le_iff_le]

def nativeUnusedThermalRow {D : Trial} {I : Type} [MeasurableSpace I]
    {choices : SourceChoices D} {F : HistoryFamily I 4}
    (row : RowIndex choices F) (key : ReservedSourceKeyV2) : Prop :=
  let T := nativeTemplateSummandV1 row
  let G := T.history.original
  let fresh := if key.originalFirst then T.second else T.first
  let old := if key.originalFirst then T.first else T.second
  thermalTestFieldCanRetain G fresh (T.original 2,T.original 3) ∧ thermalTestFieldCanRetain G fresh old

theorem unusedThermalFields_iff_nativeRow
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    {F : HistoryFamily I 4} (row : RowIndex choices F) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (z : row.occupied) :
    ReservedUnusedThermalFields key (scheduledRowMovesV1 (row.row g) z.val) ↔ nativeUnusedThermalRow row key := by
  let M := scheduledRowMovesV1 (row.row g) z.val
  let X := M.reservedSummand
  let T := nativeTemplateSummandV1 row
  let H := (row.secondCell.output.history (row.lift z)).original
  let fresh := if key.originalFirst then X.second else X.first
  let old := if key.originalFirst then X.first else X.second
  let f := if key.originalFirst then T.second else T.first
  let o := if key.originalFirst then T.first else T.second
  obtain ⟨e,hHistory,hOld,hFirst,hSecond⟩ := row.fixedNativeHistory_on_occupiedV1 g z
  have eq : cast (congrArg OriginalTree e) X.history.original = H :=
    (original_cast_eq e X.history).symm.trans (congrArg HistoryTree.original hHistory)
  change (Fin.cast e X.first.1, Fin.cast e X.first.2) = T.first at hFirst
  change (Fin.cast e X.second.1, Fin.cast e X.second.2) = T.second at hSecond
  have hF : (Fin.cast e fresh.1,Fin.cast e fresh.2) = f := by
    cases h : key.originalFirst
    · simpa only [fresh,f,h,Bool.false_eq_true,ite_false] using hFirst
    · simpa only [fresh,f,h,ite_true] using hSecond
  have hO : (Fin.cast e old.1,Fin.cast e old.2) = o := by
    cases h : key.originalFirst
    · simpa only [old,o,h,Bool.false_eq_true,ite_false] using hSecond
    · simpa only [old,o,h,ite_true] using hFirst
  have hP : (Fin.cast e (X.original 2),Fin.cast e (X.original 3)) = (T.original 2,T.original 3) :=
    Prod.ext (congrFun hOld 2) (congrFun hOld 3)
  apply (unusedThermalFields_iff_twoPairs key M).trans
  exact and_congr
    ((thermalTestFieldCanRetain_of_cast e eq fresh _ f _ hF hP).trans
      (thermalTestFieldCanRetain_shiftOriginal T.history.original (row.secondCell.relevel (row.lift z)) f _))
    ((thermalTestFieldCanRetain_of_cast e eq fresh old f o hF hO).trans
      (thermalTestFieldCanRetain_shiftOriginal T.history.original (row.secondCell.relevel (row.lift z)) f o))

theorem selectedUnusedThermalStratum_eq_nativeRow
    {D : Trial} {ext : Set (Level × Level)}
    (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (row : RowIndex choices (protectedScheduledFamilyV1 key.tied)) (hKey : row.shapeKey = (key.first,key.second))
    {S : Set key.Labels}
    (native : ∀ y : S, ∃ hy : y.val.1 ∈ ext,
      shapePoint (⟨y.val.1,ordered y.val.1 hy⟩ : ProtectedExterior) key.first key.second y.val.2 ∈ row.occupied) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    {y ∈ S | ∃ M, A.moves key y = some M ∧ ReservedUnusedThermalFields key M} =
      S ∩ {_y : key.Labels | nativeUnusedThermalRow row key} := by
  intro A
  have same (y : key.Labels) :
      y ∈ {y ∈ S | ∃ M, A.moves key y = some M ∧ ReservedUnusedThermalFields key M} ↔
        y ∈ S ∧ nativeUnusedThermalRow row key := by
    by_cases hy : y ∈ S
    · obtain ⟨he,hrow⟩ := native ⟨y,hy⟩
      let z : row.occupied := ⟨shapePoint (⟨y.1,ordered y.1 he⟩ : ProtectedExterior)
        key.first key.second y.2,hrow⟩
      have reads := selectedKeyMoves_eq_nativeRowV1 ordered choices g key y he row hKey hrow
      change (y ∈ S ∧ ∃ M, A.moves key y = some M ∧ ReservedUnusedThermalFields key M) ↔ _
      rw [reads]
      simp only [hy,true_and,Option.some.injEq]
      constructor
      · rintro ⟨M,eq,hM⟩
        subst M
        exact (unusedThermalFields_iff_nativeRow row g key z).mp hM
      · intro hFlag
        exact ⟨_,rfl,(unusedThermalFields_iff_nativeRow row g key z).mpr hFlag⟩
    · simp [hy]
  ext y
  exact same y

theorem selectedUnusedThermalStratum_measurable
    {D : Trial} {ext : Set (Level × Level)}
    (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (row : RowIndex choices (protectedScheduledFamilyV1 key.tied)) (hKey : row.shapeKey = (key.first,key.second))
    {S : Set key.Labels} (hS : MeasurableSet S)
    (native : ∀ y : S, ∃ hy : y.val.1 ∈ ext,
      shapePoint (⟨y.val.1,ordered y.val.1 hy⟩ : ProtectedExterior) key.first key.second y.val.2 ∈ row.occupied) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    MeasurableSet {y ∈ S | ∃ M, A.moves key y = some M ∧ ReservedUnusedThermalFields key M} := by
  intro A
  have h := selectedUnusedThermalStratum_eq_nativeRow ordered choices g key row hKey native
  dsimp only at h
  rw [h]
  exact hS.inter (MeasurableSet.const _)

theorem selectedUnusedThermalPiece_of_nativeRow
    {D : Trial} {K : Constants D.β}
    {i J : ℕ} {E : ExtractionInput} {precision a C V B : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    (saved : ReservedExteriorOn D i X B) (hC : 1 ≤ C)
    {ext : Set (Level × Level)} (ordered : ∀ z ∈ ext, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (choices : SourceChoices D) (g : AllGeometry choices) (key : ReservedSourceKeyV2)
    (row : RowIndex choices (protectedScheduledFamilyV1 key.tied))
    (hKey : row.shapeKey = (key.first,key.second))
    {S : Set key.Labels} (hS : MeasurableSet S) (hNonempty : S.Nonempty)
    (occupied : S ⊆ (ReservedPairedAppendsV3.ofSelection
      (protectedReuseSelectionOfScheduledV1 choices g) ordered).occupied key)
    (native : ∀ y : S, ∃ hy : y.val.1 ∈ ext,
      shapePoint (⟨y.val.1,ordered y.val.1 hy⟩ : ProtectedExterior) key.first key.second y.val.2 ∈ row.occupied)
    (hρ : 0 < D.ρ) (rows : RowKernelStatement) (scalar : AdmissibleRow (responseScalarRow D))
    (variance : Measurable (varianceMap D)) (weight : Measurable (responseWeight D))
    (thermal : key.freshPart = .thermal)
    (band : Fin key.rankCount → ℕ) (onBand : ∀ j y, y ∈ S → freeQuantile D (y.2 j) ∈ cdfBand D (band j))
    (unused : nativeUnusedThermalRow row key) :
    let A := ReservedPairedAppendsV3.ofSelection (protectedReuseSelectionOfScheduledV1 choices g) ordered
    ∃ R : {P : ReservedCoverPieceV2 D (orderedTest X) a A false i J C V // P.key = key},
      (R.property ▸ R.val.term.native.occupied : Set key.Labels) = S ∧
      (R.property ▸ R.val.bands : Fin key.rankCount → ℕ) = band ∧
      R.val.route = .unusedThermal ∧ ∀ y, R.val.term.retainedSides y = [] := by
  intro A
  apply selectedUnusedThermalPiece_of_nativeStratum test saved hC ordered choices g key row hKey hS
    hNonempty occupied native hρ rows scalar variance weight thermal band onBand
  intro y hy M hm
  obtain ⟨he,hrow⟩ := native ⟨y,hy⟩
  let z : row.occupied := ⟨shapePoint (⟨y.1,ordered y.1 he⟩ : ProtectedExterior)
    key.first key.second y.2,hrow⟩
  have reads := selectedKeyMoves_eq_nativeRowV1 ordered choices g key y he row hKey hrow
  have eq := Option.some.inj (hm.symm.trans reads)
  rw [eq]
  exact (unusedThermalFields_iff_nativeRow row g key z).mpr unused

end SKUpper.Route
