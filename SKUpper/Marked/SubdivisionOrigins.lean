module
public import SKUpper.Marked.SubdivisionPaths
public import SKUpper.Marked.SubdivisionAddresses

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

private theorem skip_succ {d : ℕ} (n : Fin (d+1)) (h : n.val < d) :
    skip n = skip (⟨n.val,h⟩ : Fin d) + 1 := by unfold skip; simp only; omega

private theorem lift_top {d : ℕ} (n : Fin d) : liftDepth n d = d+1 := by simp [liftDepth,n.isLt]

theorem origin {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) {p : List FieldStep} {j : ℕ}
    (hp : fieldNodeDepth (splitTree T n) p = some j) : SplitOrigin T n p j := by
  induction T generalizing p j with
  | leaf => exact n.elim0
  | @fork d U V ihu ihv =>
    cases p with
    | nil =>
      have he : d+1 = j := Option.some.inj hp
      subst j
      simpa only [lift_top,doubleAdvance] using (SplitOrigin.old (T:=U.fork V) (n:=n) [] d rfl)
    | cons e p =>
      cases e with
      | advance => simp [splitTree,fieldNodeDepth] at hp
      | left =>
        rcases ihu n hp with ⟨a,b,ha⟩ | ⟨a,ha,hb⟩
        · exact SplitOrigin.old (T:=U.fork V) (n:=n) (.left::a) b ha
        · exact SplitOrigin.middle (T:=U.fork V) (n:=n) (.left::a) ha hb
      | right =>
        rcases ihv n hp with ⟨a,b,ha⟩ | ⟨a,ha,hb⟩
        · exact SplitOrigin.old (T:=U.fork V) (n:=n) (.right::a) b ha
        · exact SplitOrigin.middle (T:=U.fork V) (n:=n) (.right::a) ha hb
  | @advance d U ih =>
    by_cases h : n.val < d
    · have hs := skip_succ n h
      cases p with
      | nil =>
        have he : d+1+1 = j := by simpa only [splitTree,dite_eq_left h,fieldNodeDepth,Option.some.injEq] using hp
        rw [← he,← lift_top n]
        exact SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) [] _ rfl
      | cons e p =>
        cases e with
        | left => simp [splitTree,h,fieldNodeDepth] at hp
        | right => simp [splitTree,h,fieldNodeDepth] at hp
        | advance =>
          simp only [splitTree,dite_eq_left h,fieldNodeDepth] at hp
          rcases ih ⟨n.val,h⟩ hp with ⟨a,b,ha⟩ | ⟨a,ha,hb⟩
          · have h' := SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) (.advance::a) b ha
            simpa only [hs,doubleAdvance] using h'
          · exact SplitOrigin.middle (T:=FiniteTerminalGenealogy.advance U) (n:=n) (.advance::a) ha hb
    · have hn : n.val = d := by have := n.isLt; omega
      have hs : skip n = 0 := by unfold skip; omega
      cases p with
      | nil =>
        have he : d+1+1 = j := by simpa only [splitTree,dite_eq_right h,fieldNodeDepth,Option.some.injEq] using hp
        rw [← he,← lift_top n]
        exact SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) [] _ rfl
      | cons e p =>
        cases e with
        | left => simp [splitTree,h,fieldNodeDepth] at hp
        | right => simp [splitTree,h,fieldNodeDepth] at hp
        | advance =>
          cases p with
          | nil =>
            have he : d+1 = j := by simpa only [splitTree,dite_eq_right h,fieldNodeDepth,Option.some.injEq] using hp
            subst j
            simpa only [hn,List.nil_append] using (SplitOrigin.middle (T:=FiniteTerminalGenealogy.advance U) (n:=n) [] (by simp [fieldNodeDepth,hn]) (by simp [fieldNodeDepth,hn]))
          | cons e p =>
            cases e with
            | left => simp [splitTree,h,fieldNodeDepth] at hp
            | right => simp [splitTree,h,fieldNodeDepth] at hp
            | advance =>
              have hu : fieldNodeDepth U p = some j := by simpa only [splitTree,dite_eq_right h,fieldNodeDepth] using hp
              have hj := node_count U hu
              have old := SplitOrigin.old (T:=FiniteTerminalGenealogy.advance U) (n:=n) (.advance::p) j hu
              simpa only [hs,doubleAdvance,liftDepth,ite_eq_right (show ¬ n.val < j by omega)] using old

theorem undouble_middle (s : ℕ) (p : List FieldStep) (h : p.count .advance = s) :
    undouble s (p++[.advance]) = p++[.advance] := by
  induction p generalizing s with
  | nil =>
    simp at h
    subst s; rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s (by simpa [List.count_cons] using h))
    | right => exact congrArg (.right :: ·) (ih s (by simpa [List.count_cons] using h))
    | advance =>
      simp only [List.count_cons_self] at h
      subst s
      exact congrArg (.advance :: ·) (ih _ rfl)

theorem double_middle_child (s : ℕ) (p : List FieldStep) (h : p.count .advance = s) :
    doubleAdvance s (p++[.advance]) = (p++[.advance])++[.advance] := by
  induction p generalizing s with
  | nil => simp at h; subst s; rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s (by simpa [List.count_cons] using h))
    | right => exact congrArg (.right :: ·) (ih s (by simpa [List.count_cons] using h))
    | advance =>
      simp only [List.count_cons_self] at h
      subst s
      exact congrArg (.advance :: ·) (ih _ rfl)

def contractedPoint {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices) (n : Fin H.original.depth)
    (p : List FieldStep) : TreeAddress (H.vertices+1) :=
  let b := H.contraction.point (undouble (skip n) p)
  point a.1 a.2 (if p.count .advance = skip n+1 then (b.1,a.2) else b)

end SKUpper.Subdivision
