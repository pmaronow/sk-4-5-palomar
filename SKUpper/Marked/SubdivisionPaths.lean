module
public import SKUpper.Marked.SubdivisionSchedule

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

abbrev skip {d : ℕ} (n : Fin d) := d - (n.val+1)

def doubleAdvance : ℕ → List FieldStep → List FieldStep
  | _, [] => []
  | 0, .advance::p => .advance::.advance::p
  | j+1, .advance::p => .advance::doubleAdvance j p
  | j, .left::p => .left::doubleAdvance j p
  | j, .right::p => .right::doubleAdvance j p

def undouble : ℕ → List FieldStep → List FieldStep
  | _, [] => []
  | j, .advance::p => match j with
    | 0 => if p.head? = some .advance then p else .advance::p
    | k+1 => .advance::undouble k p
  | j, .left::p => .left::undouble j p
  | j, .right::p => .right::undouble j p

theorem undouble_double (s : ℕ) (p : List FieldStep) : undouble s (doubleAdvance s p) = p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s)
    | right => exact congrArg (.right :: ·) (ih s)
    | advance => cases s with
      | zero => rfl
      | succ s => exact congrArg (.advance :: ·) (ih s)

theorem count_double (s : ℕ) (p : List FieldStep) :
    (doubleAdvance s p).count .advance =
      if p.count .advance ≤ s then p.count .advance else p.count .advance+1 := by
  induction p generalizing s with
  | nil => simp [doubleAdvance]
  | cons e p ih =>
    cases e with
    | left => simpa [doubleAdvance,List.count_cons] using ih s
    | right => simpa [doubleAdvance,List.count_cons] using ih s
    | advance =>
      cases s with
      | zero => simp [doubleAdvance,List.count_cons]
      | succ s =>
        simp only [doubleAdvance,List.count_cons_self,ih]
        split_ifs <;> omega

theorem double_above (s : ℕ) (p : List FieldStep) (h : p.count .advance ≤ s) : doubleAdvance s p = p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    cases e with
    | left => exact congrArg (.left :: ·) (ih s (by simpa [List.count_cons] using h))
    | right => exact congrArg (.right :: ·) (ih s (by simpa [List.count_cons] using h))
    | advance =>
      simp only [List.count_cons_self] at h
      cases s with
      | zero => omega
      | succ s => exact congrArg (.advance :: ·) (ih s (by omega))

theorem double_prefix (s : ℕ) {p z : List FieldStep} (h : p <+: z) :
    doubleAdvance s p <+: doubleAdvance s z := by
  obtain ⟨r,rfl⟩ := h
  induction p generalizing s with
  | nil => exact List.nil_prefix
  | cons e p ih =>
    cases e with
    | left => exact List.cons_prefix_cons.mpr ⟨rfl,ih s⟩
    | right => exact List.cons_prefix_cons.mpr ⟨rfl,ih s⟩
    | advance =>
      cases s with
      | zero => exact List.cons_prefix_cons.mpr ⟨rfl,List.cons_prefix_cons.mpr ⟨rfl,List.prefix_append p r⟩⟩
      | succ s => exact List.cons_prefix_cons.mpr ⟨rfl,ih s⟩

theorem node_count {d : ℕ} (T : FiniteTerminalGenealogy d) {p : List FieldStep} {b : ℕ}
    (h : fieldNodeDepth T p = some b) : p.count .advance + b = d := by
  induction T generalizing p b with
  | leaf =>
    cases p with
    | nil => simp_all [fieldNodeDepth]
    | cons e p => cases e <;> simp [fieldNodeDepth] at h
  | @advance d U ih =>
    cases p with
    | nil => simp_all [fieldNodeDepth]
    | cons e p =>
      cases e with
      | advance =>
        have he := ih h
        simp only [List.count_cons_self]; omega
      | left => simp [fieldNodeDepth] at h
      | right => simp [fieldNodeDepth] at h
  | fork U V ihu ihv =>
    cases p with
    | nil => simp_all [fieldNodeDepth]
    | cons e p =>
      cases e with
      | left => simpa [List.count_cons] using ihu h
      | right => simpa [List.count_cons] using ihv h
      | advance => simp [fieldNodeDepth] at h

def liftDepth (n j : ℕ) := if n < j then j+1 else j

theorem old_level (level : ℕ → Level) (n : ℕ) (q : Level) (j : ℕ) :
    splitSchedule level n q (liftDepth n j) = level j := by
  by_cases h : n < j
  · simpa only [liftDepth,ite_eq_left h] using splitSchedule_high level q h
  · simpa only [liftDepth,ite_eq_right h] using splitSchedule_low level q (Nat.le_of_not_lt h)

private theorem skip_cons {d : ℕ} (n : Fin (d+1)) (h : n.val < d) :
    skip n = skip (⟨n.val,h⟩ : Fin d) + 1 := by unfold skip; simp only; omega

private theorem skip_last {d : ℕ} (n : Fin (d+1)) (h : ¬ n.val < d) : skip n = 0 := by
  have hn := n.isLt
  unfold skip; omega

theorem old_node {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) {p : List FieldStep} {j : ℕ}
    (h : fieldNodeDepth T p = some j) :
    fieldNodeDepth (splitTree T n) (doubleAdvance (skip n) p) = some (liftDepth n.val j) := by
  induction T generalizing p j with
  | leaf => exact n.elim0
  | @advance d U ih =>
    cases p with
    | nil => simpa [fieldNodeDepth,doubleAdvance,liftDepth,n.isLt,splitTree] using congrArg (Option.map (liftDepth n.val)) h
    | cons e p =>
      cases e with
      | left => simp [fieldNodeDepth] at h
      | right => simp [fieldNodeDepth] at h
      | advance =>
        by_cases lt : n.val < d
        · rw [skip_cons n lt]
          simpa only [splitTree,dite_eq_left lt,doubleAdvance,fieldNodeDepth] using (ih ⟨n.val,lt⟩ h)
        · have hc := node_count U h
          have hn := n.isLt
          rw [skip_last n lt]
          simpa only [splitTree,dite_eq_right lt,doubleAdvance,fieldNodeDepth,liftDepth,
            ite_eq_right (show ¬n.val < j by omega)] using h
  | @fork d U V ihu ihv =>
    cases p with
    | nil =>
      have hj : d = j := Option.some.inj h
      subst j; simp [splitTree,doubleAdvance,fieldNodeDepth,liftDepth,n.isLt]
    | cons e p =>
      cases e with
      | left => exact ihu n h
      | right => exact ihv n h
      | advance => simp [fieldNodeDepth] at h

inductive SplitOrigin {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) : List FieldStep → ℕ → Prop
  | old (p j) (h : fieldNodeDepth T p = some j) : SplitOrigin T n (doubleAdvance (skip n) p) (liftDepth n.val j)
  | middle (p : List FieldStep) (parent : fieldNodeDepth T p = some (n.val+1))
      (child : fieldNodeDepth T (p++[.advance]) = some n.val) :
      SplitOrigin T n (p++[.advance]) (n.val+1)

end SKUpper.Subdivision
