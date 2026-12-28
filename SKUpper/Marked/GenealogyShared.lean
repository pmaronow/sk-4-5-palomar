module
public import SKUpper.Marked.GenealogyObservations

public section
noncomputable section
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem fieldAlong_before_entry {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hq : Antitone q) (T : FiniteTerminalGenealogy d) (a : SpinAddress T) (x : Fin m → ℝ)
    (y : Records (VectorBrownianSample m) (Configuration m) T) (r : Level)
    (h : r ≤ q d) : fieldAlong R q T a x y r = x := by
  induction T with
  | leaf => rw [fieldAlong]
  | @advance d U ih =>
    have hb : r ≤ q d := h.trans (hq (Nat.le_succ d))
    simp only [fieldAlong, hb, ite_true, observedSegment, min_eq_right hb, max_eq_left h, edgeField_self]
  | fork U V ihU ihV =>
    cases a with
    | inl a => simpa only [fieldAlong, Sum.elim_inl] using ihU a y.1 h
    | inr a => simpa only [fieldAlong, Sum.elim_inr] using ihV a y.2 h

theorem fieldAlong_agree_before_meet {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hq : Antitone q) (T : FiniteTerminalGenealogy d) (a b : SpinAddress T) (x : Fin m → ℝ)
    (y : Records (VectorBrownianSample m) (Configuration m) T) (r : Level)
    (h : r ≤ meetLevel q a b) :
    fieldAlong R q T a x y r = fieldAlong R q T b x y r := by
  induction T generalizing x with
  | leaf => simp only [fieldAlong]
  | @advance d U ih =>
    simp only [fieldAlong]
    by_cases hr : r ≤ q d
    · simp only [hr, ite_true]
    · simp only [hr, ite_false]
      exact ih a b _ y.2 h
  | @fork d U V ihU ihV =>
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [fieldAlong, Sum.elim_inl]
        exact ihU a b x y.1 h
      | inr b =>
        simp only [fieldAlong, Sum.elim_inl, Sum.elim_inr]
        exact (fieldAlong_before_entry R q hq U a x y.1 r h).trans
          (fieldAlong_before_entry R q hq V b x y.2 r h).symm
    | inr a =>
      cases b with
      | inl b =>
        simp only [fieldAlong, Sum.elim_inl, Sum.elim_inr]
        exact (fieldAlong_before_entry R q hq V a x y.2 r h).trans
          (fieldAlong_before_entry R q hq U b x y.1 r h).symm
      | inr b =>
        simp only [fieldAlong, Sum.elim_inr]
        exact ihV a b x y.2 h

end SKUpper
