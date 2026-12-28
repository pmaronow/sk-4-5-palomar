module
public import SKUpper.Marked.NativeMoveSchedule
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
public import SKUpper.Marked.GenealogyProtected
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

namespace SKUpper.Marked.NativeSchedule

abbrev ProtectedExterior := {z : Level × Level // 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1}

abbrev SingleForkExterior := Set.Ioo (0 : Level) 1

def referenceEarly : Level := ⟨1/3,by constructor <;> norm_num⟩
def referenceLate : Level := ⟨2/3,by constructor <;> norm_num⟩
theorem referenceEarly_pos : 0 < referenceEarly := by
  change (0 : ℝ) < 1/3
  norm_num
theorem reference_order : referenceEarly < referenceLate := by
  change (1/3 : ℝ) < 2/3
  norm_num
theorem referenceLate_lt : referenceLate < 1 := by
  change (2/3 : ℝ) < 1
  norm_num

abbrev strictRef :=
  ProtectedGenealogy.strictHistory protectedLabels referenceEarly_pos reference_order referenceLate_lt

abbrev tiedRef :=
  ProtectedGenealogy.tiedHistory protectedLabels referenceEarly_pos (reference_order.trans referenceLate_lt)

def strictAnchors (p q : Level) : Fin 4 → Level := ![0,q,p,1]
def tiedAnchors (q : Level) : Fin 3 → Level := ![0,q,1]

theorem strictAnchors_mono {p q : Level} (h₀ : 0 < q) (h₁ : q < p) (h₂ : p < 1) :
    StrictMono (strictAnchors p q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [strictAnchors] at hij ⊢ <;> order

theorem tiedAnchors_mono {q : Level} (h₀ : 0 < q) (h₁ : q < 1) :
    StrictMono (tiedAnchors q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [tiedAnchors] at hij ⊢ <;> order

theorem strictClock :
    ∃ e : ProtectedExterior → Level ≃o Level,
      (∀ z i, e z (strictAnchors referenceLate referenceEarly i) =
        strictAnchors z.val.1 z.val.2 i) ∧ (∀ t, Measurable (fun z => e z t)) :=
  interpolateLevels _ _
    (fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_subtype_coe.snd
      · exact measurable_subtype_coe.fst
      · exact measurable_const)
    (fun z i j => (strictAnchors_mono referenceEarly_pos reference_order referenceLate_lt).le_iff_le.trans
      (strictAnchors_mono z.property.1 z.property.2.1 z.property.2.2).le_iff_le.symm)
    0 3 rfl rfl (fun _ => rfl) (fun _ => rfl)

theorem tiedClock :
    ∃ e : ProtectedExterior → Level ≃o Level,
      (∀ z i, e z (tiedAnchors referenceEarly i) = tiedAnchors z.val.2 i) ∧
      (∀ t, Measurable (fun z => e z t)) :=
  interpolateLevels _ _
    (fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_subtype_coe.snd
      · exact measurable_const)
    (fun z i j => (tiedAnchors_mono referenceEarly_pos (reference_order.trans referenceLate_lt)).le_iff_le.trans
      (tiedAnchors_mono z.property.1 (z.property.2.1.trans z.property.2.2)).le_iff_le.symm)
    0 2 rfl rfl (fun _ => rfl) (fun _ => rfl)

abbrev strictFamily : HistoryFamily ProtectedExterior 4 :=
  ⟨strictRef, strictClock.choose, strictClock.choose_spec.2, fun _ _ => 0, fun _ => measurable_const⟩

abbrev tiedFamily : HistoryFamily ProtectedExterior 4 :=
  ⟨tiedRef, tiedClock.choose, tiedClock.choose_spec.2, fun _ _ => 0, fun _ => measurable_const⟩

theorem strict_atEarly (z : ProtectedExterior) : strictFamily.relevel z referenceEarly = z.val.2 :=
  strictClock.choose_spec.1 z 1

theorem strict_atLate (z : ProtectedExterior) : strictFamily.relevel z referenceLate = z.val.1 :=
  strictClock.choose_spec.1 z 2

theorem tied_atEarly (z : ProtectedExterior) : tiedFamily.relevel z referenceEarly = z.val.2 :=
  tiedClock.choose_spec.1 z 1

theorem retimed_protected {p q p' q' : Level} {H : HistoryTree 4}
    {e : Level ≃o Level} {ranks : ℕ → ℝ} (hp : e p = p') (hq : e q = q')
    (hh : IsProtectedOriginal p q H.original) :
    IsProtectedOriginal p' q' (transportHistory H e ranks).original := by
  obtain ⟨ha,he⟩ := hh
  have eq : e ∘ protectedSchedule p q = protectedSchedule p' q' := by
    funext i
    match i with
    | 0 => exact timeOne e
    | 1 => exact hp
    | 2 => exact hq
    | _+3 => exact timeZero e
  refine ⟨eq ▸ e.monotone.comp_antitone ha,?_⟩
  change shiftOriginal H.original e = _
  rw [he]
  simp [shiftOriginal, eq]

theorem strict_original (z : ProtectedExterior) :
    IsProtectedOriginal z.val.1 z.val.2 (strictFamily.history z).original := by
  let h := (Marked.protectedSchedule_antitone_iff _ _).2 reference_order.le
  exact retimed_protected (strict_atLate z) (strict_atEarly z)
    ⟨h, ProtectedGenealogy.strictHistory_original _ referenceEarly_pos reference_order referenceLate_lt h⟩

theorem tied_original (z : ProtectedExterior) :
    IsProtectedOriginal z.val.2 z.val.2 (tiedFamily.history z).original := by
  let h := (Marked.protectedSchedule_antitone_iff referenceEarly referenceEarly).2 le_rfl
  exact retimed_protected (tied_atEarly z) (tied_atEarly z)
    ⟨h, ProtectedGenealogy.tiedHistory_original _ referenceEarly_pos
      (reference_order.trans referenceLate_lt) h⟩

def strictAppends {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices) :
    Route.ScheduledAppends D ProtectedExterior 4 := pipeline choices geometry strictFamily

def tiedAppends {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices) :
    Route.ScheduledAppends D ProtectedExterior 4 := pipeline choices geometry tiedFamily

theorem singleForkClock :
    ∃ e : SingleForkExterior → Level ≃o Level,
      (∀ z i, e z (tiedAnchors referenceEarly i) = tiedAnchors z.val i) ∧
      (∀ t, Measurable (fun z => e z t)) :=
  interpolateLevels _ _
    (fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_subtype_coe
      · exact measurable_const)
    (fun z i j =>
      (tiedAnchors_mono referenceEarly_pos (reference_order.trans referenceLate_lt)).le_iff_le.trans
        (tiedAnchors_mono z.property.1 z.property.2).le_iff_le.symm)
    0 2 rfl rfl (fun _ => rfl) (fun _ => rfl)

abbrev singleForkFamily : HistoryFamily SingleForkExterior 2 :=
  ⟨(singleForkBaseV4 referenceEarly).val, singleForkClock.choose, singleForkClock.choose_spec.2,
    fun _ _ => 0, fun _ => measurable_const⟩

theorem singleFork_atOriginal (q : SingleForkExterior) :
    singleForkFamily.relevel q referenceEarly = q.val := singleForkClock.choose_spec.1 q 1

theorem singleFork_original (q : SingleForkExterior) :
    IsSingleForkOriginal q.val (singleForkFamily.history q).original := by
  obtain ⟨h, he⟩ := (singleForkBaseV4 referenceEarly).property.1
  let e := singleForkFamily.relevel q
  have eq : e ∘ singleForkSchedule referenceEarly = singleForkSchedule q.val := by
    funext i
    match i with
    | 0 => exact timeOne e
    | 1 => exact singleFork_atOriginal q
    | _+2 => exact timeZero e
  refine ⟨eq ▸ e.monotone.comp_antitone h, ?_⟩
  change shiftOriginal (singleForkBaseV4 referenceEarly).val.original e = _
  rw [he]
  simp [shiftOriginal, eq]

theorem singleFork_named (q : SingleForkExterior) :
    NamedOriginalFork (singleForkFamily.history q) 0 [.advance] := by
  obtain ⟨M, hM, hn, hr, hp⟩ := (singleForkBaseV4 referenceEarly).property.2.1
  let e := singleForkFamily.relevel q
  let N := shiftMark (singleForkFamily.ranks q) M
  refine ⟨N, List.mem_map.mpr ⟨M,hM,rfl⟩, hn, ?_, ?_⟩
  · change M.rank.map _ = none
    rw [hr]
    rfl
  · change timePoint e ((singleForkBaseV4 referenceEarly).val.contraction.point [.advance]) = _
    rw [hp]
    rfl

theorem singleFork_nextMark (q : SingleForkExterior) : (singleForkFamily.history q).nextMark = 1 :=
  (singleForkBaseV4 referenceEarly).property.2.2

def singleForkAppends {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices) :
    Route.ScheduledAppends D SingleForkExterior 2 := pipeline choices geometry singleForkFamily

def singleForkFirstMove (q : SingleForkExterior) (w : ℝ) :
    WithinMove (singleForkFamily.history q).vertices 2 :=
  .oldFresh 0 (.inr ((singleForkFamily.history q).skeleton.terminal 0, w))

abbrev singleForkFirstAppend {D : Trial} (choices : SourceChoices D)
    (geometry : AllGeometry choices) (q : SingleForkExterior) (w : ℝ) :=
  (singleForkFirstMove q w).apply ((singleForkAppends choices geometry).first q)

def singleForkSecondMove {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices)
    (q : SingleForkExterior) (w v : ℝ) :
    WithinMove (singleForkFirstAppend choices geometry q w).after.vertices
      (singleForkFirstAppend choices geometry q w).arity :=
  let A := singleForkFirstAppend choices geometry q w
  let a := ((singleForkFamily.history q).skeleton.terminal 1, freeQuantile D v)
  .oldFresh (A.keep.spin 1) (.inr ((A.keep.point a).1, v))

def singleForkSecondAppend {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices)
    (q : SingleForkExterior) (w v : ℝ) : AddressedAppend (singleForkFirstAppend choices geometry q w).after :=
  (singleForkSecondMove choices geometry q w v).apply
    ((singleForkAppends choices geometry).second q (singleForkFirstMove q w))

def singleForkOldInFinal {D : Trial} (choices : SourceChoices D) (geometry : AllGeometry choices)
    (q : SingleForkExterior) (w v : ℝ) : Fin 2 → Fin (singleForkSecondAppend choices geometry q w v).arity :=
  (singleForkSecondAppend choices geometry q w v).keep.spin ∘ (singleForkFirstAppend choices geometry q w).keep.spin

end SKUpper.Marked.NativeSchedule
