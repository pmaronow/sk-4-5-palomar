module
public import SKUpper.Marked.GenealogyShared
public import SKUpper.Marked.ContinuationGraft

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def blankThermalRowRecordV3 {m : ℕ} : {d : ℕ} → (T : FiniteTerminalGenealogy d) → RowRecords m T
  | _, .leaf => fun _ => false
  | _, .advance T => (0, blankThermalRowRecordV3 T)
  | _, .fork U V => (blankThermalRowRecordV3 U, blankThermalRowRecordV3 V)

def retainedThermalRecordV3 {m : ℕ} (q : ℕ → Level) (cut : Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) : (SpinAddress T → Prop) → RowRecords m T → RowRecords m T :=
  match T with
  | .leaf => fun hide z => if hide () then blankThermalRowRecordV3 .leaf else z
  | .fork U V => fun hide z =>
      (retainedThermalRecordV3 q cut U (hide ∘ Sum.inl) z.1,
        retainedThermalRecordV3 q cut V (hide ∘ Sum.inr) z.2)
  | @FiniteTerminalGenealogy.advance d U => fun hide z =>
      if q (d+1) = cut ∧ cut < q d ∧ ∃ a, hide a then blankThermalRowRecordV3 (.advance U)
      else (z.1, retainedThermalRecordV3 q cut U hide z.2)
termination_by structural T

theorem measurable_retainedThermalRecordV3 {m j : ℕ} (q : ℕ → Level) (cut : Level)
    (T : FiniteTerminalGenealogy j) (hide : SpinAddress T → Prop) :
    Measurable (retainedThermalRecordV3 (m := m) q cut T hide) := by
  induction T with
  | leaf =>
    by_cases h : hide ()
    · simpa only [retainedThermalRecordV3, h, ite_true] using (measurable_const (a := blankThermalRowRecordV3 (m := m) .leaf))
    · simp only [retainedThermalRecordV3, h, ite_false]
      exact measurable_id
  | fork U V ihU ihV =>
    simp only [retainedThermalRecordV3]
    change Measurable (fun z : RowRecords m U × RowRecords m V =>
      ((retainedThermalRecordV3 q cut U (hide ∘ Sum.inl)) z.1,
        (retainedThermalRecordV3 q cut V (hide ∘ Sum.inr)) z.2))
    exact ((ihU (hide ∘ Sum.inl)).comp measurable_fst).prodMk
      ((ihV (hide ∘ Sum.inr)).comp measurable_snd)
  | @advance d U ih =>
    by_cases h : q (d+1) = cut ∧ cut < q d ∧ ∃ a, hide a
    · have hfun : retainedThermalRecordV3 (m := m) q cut (.advance U) hide =
          fun _ => blankThermalRowRecordV3 (.advance U) := by
        funext z
        rw [retainedThermalRecordV3]
        exact ite_eq_left h
      rw [hfun]
      exact measurable_const
    · simp only [retainedThermalRecordV3, h, ite_false]
      change Measurable (fun z : VectorBrownianSample m × RowRecords m U =>
        (z.1,(retainedThermalRecordV3 q cut U hide) z.2))
      exact measurable_fst.prodMk ((ih hide).comp measurable_snd)

private theorem observationCommonLevel_le_depthV3 {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : observationCommonLevel T a b ≤ d := by
  induction T with
  | leaf => exact Nat.zero_le _
  | advance U ih => exact (ih a b).trans (Nat.le_succ _)
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact ihU a b
      | inr b => exact le_rfl
    | inr a =>
      cases b with
      | inl b => exact le_rfl
      | inr b => exact ihV a b

theorem spinAt_retainedThermalRecordV3 {m d : ℕ} (q : ℕ → Level) (hq : Antitone q) (cut : Level)
    (T : FiniteTerminalGenealogy d) (hide : SpinAddress T → Prop) (b : SpinAddress T)
    (hb : ∀ a, hide a → a ≠ b ∧ meetLevel q a b ≤ cut) (z : RowRecords m T) :
    spinAt b (retainedThermalRecordV3 q cut T hide z) = spinAt b z := by
  induction T with
  | leaf =>
    cases b
    have h : ¬hide () := fun ht => (hb () ht).1 rfl
    simp [retainedThermalRecordV3, h, spinAt]
  | fork U V ihU ihV =>
    cases b with
    | inl b =>
      simpa only [retainedThermalRecordV3, spinAt, observationLeafSpin, Sum.elim_inl] using
        ihU (hide ∘ Sum.inl) b (fun a h => ⟨fun e => (hb (.inl a) h).1 (congrArg Sum.inl e),
        (hb (.inl a) h).2⟩) z.1
    | inr b =>
      simpa only [retainedThermalRecordV3, spinAt, observationLeafSpin, Sum.elim_inr] using
        ihV (hide ∘ Sum.inr) b (fun a h => ⟨fun e => (hb (.inr a) h).1 (congrArg Sum.inr e),
        (hb (.inr a) h).2⟩) z.2
  | @advance d U ih =>
    have h : ¬(q (d+1) = cut ∧ cut < q d ∧ ∃ a, hide a) := by
      rintro ⟨_,hlt,a,ha⟩
      exact hlt.not_ge ((hq (observationCommonLevel_le_depthV3 U a b)).trans (hb a ha).2)
    simp only [retainedThermalRecordV3, h, ite_false]
    exact ih hide b hb z.2

theorem fieldAlong_retainedThermalRecordV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hq : Antitone q) (cut : Level) (T : FiniteTerminalGenealogy d)
    (hide : SpinAddress T → Prop) (b : SpinAddress T) (x : Fin m → ℝ) (z : RowRecords m T)
    (r : Level) (hb : r ≤ cut ∨ ∀ a, hide a → meetLevel q a b ≤ cut) :
    fieldAlong R q T b x (retainedThermalRecordV3 q cut T hide z) r = fieldAlong R q T b x z r := by
  induction T generalizing x with
  | leaf => simp only [fieldAlong]
  | fork U V ihU ihV =>
    cases b with
    | inl b =>
      simpa only [fieldAlong, retainedThermalRecordV3, Sum.elim_inl] using
        ihU (hide ∘ Sum.inl) b x z.1 (hb.imp id fun h a => h (.inl a))
    | inr b =>
      simpa only [fieldAlong, retainedThermalRecordV3, Sum.elim_inr] using
        ihV (hide ∘ Sum.inr) b x z.2 (hb.imp id fun h a => h (.inr a))
  | @advance d U ih =>
    by_cases h : q (d+1) = cut ∧ cut < q d ∧ ∃ a, hide a
    · have hr : r ≤ q (d+1) := by
        rw [h.1]
        refine hb.resolve_right ?_
        obtain ⟨a,ha⟩ := h.2.2
        exact fun sep => h.2.1.not_ge ((hq (observationCommonLevel_le_depthV3 U a b)).trans (sep a ha))
      rw [fieldAlong_before_entry R q hq (.advance U) b x _ r hr,
        fieldAlong_before_entry R q hq (.advance U) b x z r hr]
    · simp only [retainedThermalRecordV3, h, ite_false]
      by_cases hr : r ≤ q d
      · simp only [fieldAlong, hr, ite_true]
      · simp only [fieldAlong, hr, ite_false]
        exact ih hide b _ z.2 hb

end SKUpper.Marked
