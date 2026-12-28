module
public import SKUpper.Marked.SubdivisionOrigins
public import SKUpper.Marked.SubdivisionPathOrder

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem double_injective (s : ℕ) : Function.Injective (doubleAdvance s) :=
  fun p z h => (undouble_double s p).symm.trans ((congrArg (undouble s) h).trans (undouble_double s z))

theorem double_reflect_prefix (s : ℕ) {p z : List FieldStep}
    (h : doubleAdvance s p <+: doubleAdvance s z) : p <+: z := by
  induction p generalizing s z with
  | nil => exact List.nil_prefix
  | cons a p ih =>
    cases z with
    | nil => cases a <;> cases s <;> simp [doubleAdvance] at h
    | cons b z =>
      cases a <;> cases b <;> cases s <;> simp only [doubleAdvance,List.cons_prefix_cons] at h
      all_goals first
      | exact List.cons_prefix_cons.mpr ⟨rfl,ih _ h.2⟩
      | exact List.cons_prefix_cons.mpr ⟨rfl,h.2.2⟩
      | exact (by cases h.1)

theorem double_length (s : ℕ) (p : List FieldStep) :
    (doubleAdvance s p).length = p.length + if s < p.count .advance then 1 else 0 := by
  induction p generalizing s with
  | nil => simp [doubleAdvance]
  | cons e p ih =>
    cases e with
    | left => simp [doubleAdvance,List.count_cons,ih]; omega
    | right => simp [doubleAdvance,List.count_cons,ih]; omega
    | advance =>
      cases s with
      | zero => simp [doubleAdvance]
      | succ s => simp [doubleAdvance,ih]; omega

theorem old_adjacent (s : ℕ) (p z : List FieldStep) (e : FieldStep)
    (h : doubleAdvance s z = doubleAdvance s p ++ [e]) : ∃ t, z = p++[t] := by
  have hp := double_reflect_prefix s (p:=p) (z:=z) (h ▸ List.prefix_append _ _)
  obtain ⟨r,rfl⟩ := hp
  have len := congrArg List.length h
  simp only [List.length_append,List.length_singleton,double_length,List.count_append] at len
  have hr : r.length = 1 := by
    by_cases e1 : s < p.count .advance <;> by_cases e2 : s < p.count .advance + r.count .advance <;>
      simp only [e1,e2,ite_true,ite_false] at len <;> try omega
    cases r <;> simp_all
  obtain ⟨t,rt⟩ := List.length_eq_one_iff.mp hr
  exact ⟨t,rt ▸ rfl⟩

theorem node_half {d : ℕ} (T : FiniteTerminalGenealogy d) (level : ℕ → Level) (mono : Antitone level)
    (m : ℕ) (p : List FieldStep) (s : FieldStep) (j b : ℕ)
    (hp : fieldNodeDepth T p = some j) (hb : fieldNodeDepth T (p++[s]) = some b) :
    level b ≤ level m ∨ level m ≤ level j := by
  have h1 := node_count T hp
  have h2 := node_count T hb
  have hs : [s].count FieldStep.advance ≤ 1 := by cases s <;> decide
  rw [List.count_append] at h2
  rcases le_or_gt m b with h | h
  · exact Or.inl (mono h)
  · exact Or.inr (mono (by omega))

theorem middle_to_old {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d)
    {p z : List FieldStep} {s : FieldStep} (hp : fieldNodeDepth T p = some (n.val+1))
    (e : doubleAdvance (skip n) z = (p++[FieldStep.advance])++[s]) : z = p++[FieldStep.advance] := by
  have cs : p.count .advance = skip n := by have := node_count T hp; unfold skip; omega
  have cnt := congrArg (List.count FieldStep.advance) e
  rw [count_double] at cnt
  have sc : s = .advance := by
    cases s with
    | advance => rfl
    | left => simp [List.count_append,List.count_singleton,cs] at cnt; split at cnt <;> omega
    | right => simp [List.count_append,List.count_singleton,cs] at cnt; split at cnt <;> omega
  exact double_injective _ (e.trans (sc ▸ (double_middle_child _ _ cs).symm))

end SKUpper.Subdivision
