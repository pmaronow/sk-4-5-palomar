module
public import SKUpper.Marked.SubdivisionOrigins

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem terminal_congr_equiv {d : ℕ} {T U : FiniteTerminalGenealogy d} (h : T = U) {A : Type}
    (e : A ≃ SpinAddress T) (f : A ≃ SpinAddress U) (he : HEq e f) (s : A) :
    terminalNode T (e s) = terminalNode U (f s) := by
  subst U
  cases he
  rfl

theorem terminal_double {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) (s : SpinAddress T) :
    terminalNode (splitTree T n) (spinEquiv T n s) = doubleAdvance (skip n) (terminalNode T s) := by
  induction T with
  | leaf => exact n.elim0
  | @fork d U V ihu ihv =>
    cases s with
    | inl s => exact congrArg (.left :: ·) (ihu n s)
    | inr s => exact congrArg (.right :: ·) (ihv n s)
  | @advance d U ih =>
    by_cases h : n.val < d
    · have hskip : skip n = skip (⟨n.val,h⟩ : Fin d)+1 := by unfold skip; simp only; omega
      have hh : splitTree (.advance U) n = .advance (splitTree U ⟨n.val,h⟩) := by simp [splitTree,h]
      refine (terminal_congr_equiv hh _ (spinEquiv U ⟨n.val,h⟩) ?_ s).trans ?_
      · simp only [spinEquiv,h,dif_pos]
        first | rfl | exact HEq.trans (cast_heq _ _) (cast_heq _ _) | simp [eq_mpr_eq_cast]
      · simpa only [terminalNode,hskip,doubleAdvance] using congrArg (.advance :: ·) (ih ⟨n.val,h⟩ s)
    · have hn := n.isLt
      have hskip : skip n = 0 := by unfold skip; omega
      have hh : splitTree (.advance U) n = .advance (.advance U) := by simp [splitTree,h]
      refine (terminal_congr_equiv hh _ (Equiv.refl _) ?_ s).trans ?_
      · simp only [spinEquiv,h,dif_neg]
        first | rfl | exact HEq.trans (cast_heq _ _) (cast_heq _ _) | simp [eq_mpr_eq_cast]
      · simp only [terminalNode,hskip,doubleAdvance,Equiv.refl_apply]

end SKUpper.Subdivision
