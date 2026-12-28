module
public import SKUpper.Marked.GenealogyVertex

@[expose] public section
noncomputable section
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy FieldStep

def graftOldPath {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) : List FieldStep :=
  match v, p with
  | .root _, p => left :: p
  | .child u, .advance :: p => advance :: graftOldPath u p
  | .left u, .left :: p => left :: graftOldPath u p
  | .right u, .right :: p => right :: graftOldPath u p
  | _, p => p
termination_by structural v

def graftFreshPath {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (n : ℕ) : List FieldStep :=
  nativeVertexPath v ++ right :: List.replicate n advance

theorem fieldNodeDepth_graftOldPath {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) :
    fieldNodeDepth (finiteCascadeVertexGraft v) (graftOldPath v p) = fieldNodeDepth T p := by
  induction v generalizing p with
  | root T => simp [graftOldPath, fieldNodeDepth]
  | child v ih =>
    cases p with
    | nil => simp [graftOldPath, fieldNodeDepth]
    | cons s p => cases s <;> simp [graftOldPath, fieldNodeDepth, ih]
  | left v ih =>
    cases p with
    | nil => simp [graftOldPath, fieldNodeDepth]
    | cons s p => cases s <;> simp [graftOldPath, fieldNodeDepth, ih]
  | right v ih =>
    cases p with
    | nil => simp [graftOldPath, fieldNodeDepth]
    | cons s p => cases s <;> simp [graftOldPath, fieldNodeDepth, ih]

theorem fieldNodeDepth_graftSite {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) :
    fieldNodeDepth (finiteCascadeVertexGraft v) (nativeVertexPath v) = some v.depth := by
  induction v with
  | root T => simp [nativeVertexPath, fieldNodeDepth]
  | child v ih => simpa [nativeVertexPath, fieldNodeDepth] using ih
  | left v ih => simpa [nativeVertexPath, fieldNodeDepth] using ih
  | right v ih => simpa [nativeVertexPath, fieldNodeDepth] using ih

private theorem fieldNodeDepth_linear_replicate {d n : ℕ} (h : n ≤ d) :
    fieldNodeDepth (finiteCascadeLinearTerminalTree d) (List.replicate n advance) = some (d-n) := by
  induction d generalizing n with
  | zero => obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h; rfl
  | succ d ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simpa [List.replicate_succ, fieldNodeDepth] using ih (Nat.le_of_succ_le_succ h)

theorem fieldNodeDepth_graftFreshPath {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (n : ℕ) (h : n ≤ v.depth) :
    fieldNodeDepth (finiteCascadeVertexGraft v) (graftFreshPath v n) = some (v.depth-n) := by
  induction v with
  | root T => simpa [graftFreshPath, nativeVertexPath, fieldNodeDepth] using fieldNodeDepth_linear_replicate h
  | child v ih =>
    simpa [graftFreshPath, nativeVertexPath, fieldNodeDepth] using ih h
  | left v ih =>
    simpa [graftFreshPath, nativeVertexPath, fieldNodeDepth] using ih h
  | right v ih =>
    simpa [graftFreshPath, nativeVertexPath, fieldNodeDepth] using ih h

private theorem fieldNodeDepth_linear_cases {d j : ℕ} {p : List FieldStep}
    (h : fieldNodeDepth (finiteCascadeLinearTerminalTree d) p = some j) :
    ∃ n ≤ d, p = List.replicate n FieldStep.advance ∧ j = d-n := by
  induction d generalizing p j with
  | zero =>
    cases p with
    | nil =>
      have he : (0 : ℕ) = j := Option.some.inj h
      exact ⟨0, le_rfl, rfl, he.symm⟩
    | cons a p => cases a <;> simp [fieldNodeDepth] at h
  | succ d ih =>
    cases p with
    | nil =>
      have he : d+1 = j := Option.some.inj h
      exact ⟨0, Nat.zero_le _, rfl, he.symm⟩
    | cons a p =>
      cases a <;> simp only [fieldNodeDepth, reduceCtorEq] at h
      obtain ⟨n, hn, hp, hj⟩ := ih h
      exact ⟨n+1, Nat.succ_le_succ hn, by rw [hp, List.replicate_succ], by omega⟩

inductive GraftPathOrigin {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) (j : ℕ) : Prop
  | old (a : List FieldStep) (path_eq : p = graftOldPath v a)
      (depth_eq : fieldNodeDepth T a = some j)
  | site (path_eq : p = nativeVertexPath v) (depth_eq : j = v.depth)
  | fresh (n : ℕ) (bound : n ≤ v.depth) (path_eq : p = graftFreshPath v n)
      (depth_eq : j = v.depth-n)

theorem graftPathOrigin {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {p : List FieldStep} {j : ℕ}
    (h : fieldNodeDepth (finiteCascadeVertexGraft v) p = some j) :
    GraftPathOrigin v p j := by
  induction v generalizing p j with
  | @root e T =>
    cases p with
    | nil => exact .site rfl (Option.some.inj h).symm
    | cons a p =>
      cases a with
      | advance => simp [fieldNodeDepth] at h
      | left => exact .old p rfl (by simpa [fieldNodeDepth] using h)
      | right =>
        have he : fieldNodeDepth (finiteCascadeLinearTerminalTree e) p = some j := by
          simpa [fieldNodeDepth] using h
        obtain ⟨n, hn, hp, hj⟩ := fieldNodeDepth_linear_cases he
        exact .fresh n hn (by simp [graftFreshPath, nativeVertexPath, hp]) hj
  | child v ih =>
    cases p with
    | nil => exact .old [] rfl h
    | cons a p =>
      cases a <;> simp only [fieldNodeDepth, reduceCtorEq] at h
      rcases ih h with ⟨a, ha, hd⟩ | ⟨ha, hd⟩ | ⟨n, hn, ha, hd⟩
      · exact .old (advance :: a) (by simp [graftOldPath, ha]) (by simpa [fieldNodeDepth] using hd)
      · exact .site (by simp [nativeVertexPath, ha]) hd
      · exact .fresh n hn (by simp [graftFreshPath, nativeVertexPath, ha]) hd
  | left v ih =>
    cases p with
    | nil => exact .old [] rfl h
    | cons a p =>
      cases a <;> simp only [fieldNodeDepth, reduceCtorEq] at h
      · rcases ih h with ⟨a, ha, hd⟩ | ⟨ha, hd⟩ | ⟨n, hn, ha, hd⟩
        · exact .old (left :: a) (by simp [graftOldPath, ha]) (by simpa [fieldNodeDepth] using hd)
        · exact .site (by simp [nativeVertexPath, ha]) hd
        · exact .fresh n hn (by simp [graftFreshPath, nativeVertexPath, ha]) hd
      · exact .old (right :: p) rfl (by simpa [fieldNodeDepth] using h)
  | right v ih =>
    cases p with
    | nil => exact .old [] rfl h
    | cons a p =>
      cases a <;> simp only [fieldNodeDepth, reduceCtorEq] at h
      · exact .old (left :: p) rfl (by simpa [fieldNodeDepth] using h)
      · rcases ih h with ⟨a, ha, hd⟩ | ⟨ha, hd⟩ | ⟨n, hn, ha, hd⟩
        · exact .old (right :: a) (by simp [graftOldPath, ha]) (by simpa [fieldNodeDepth] using hd)
        · exact .site (by simp [nativeVertexPath, ha]) hd
        · exact .fresh n hn (by simp [graftFreshPath, nativeVertexPath, ha]) hd

theorem graftOldPath_prefix_iff {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p q : List FieldStep) :
    graftOldPath v p <+: graftOldPath v q ↔ p <+: q := by
  induction v generalizing p q with
  | root T => simp [graftOldPath]
  | child v ih =>
    cases p <;> cases q <;> try simp [graftOldPath] <;> rename_i a p b q <;> cases a <;> cases b <;>
      simp [graftOldPath, ih]
  | left v ih =>
    cases p <;> cases q <;> try simp [graftOldPath] <;> rename_i a p b q <;> cases a <;> cases b <;>
      simp [graftOldPath, ih]
  | right v ih =>
    cases p <;> cases q <;> try simp [graftOldPath] <;> rename_i a p b q <;> cases a <;> cases b <;>
      simp [graftOldPath, ih]

theorem graftOldPath_site_prefix_iff {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) :
    nativeVertexPath v <+: graftOldPath v p ↔ nativeVertexPath v <+: p := by
  induction v generalizing p with
  | root T => simp [nativeVertexPath]
  | child v ih => cases p with
    | nil => simp [graftOldPath, nativeVertexPath]
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath, ih]
  | left v ih => cases p with
    | nil => simp [graftOldPath, nativeVertexPath]
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath, ih]
  | right v ih => cases p with
    | nil => simp [graftOldPath, nativeVertexPath]
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath, ih]

theorem graftOldPath_length {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) :
    (graftOldPath v p).length = p.length + if nativeVertexPath v <+: p then 1 else 0 := by
  induction v generalizing p with
  | root T => simp [graftOldPath, nativeVertexPath]
  | child v ih => cases p with
    | nil => simp [graftOldPath, nativeVertexPath]
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath, ih, Nat.add_assoc]
                  exact Nat.add_comm _ _
  | left v ih => cases p with
    | nil => simp [graftOldPath, nativeVertexPath]
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath, ih, Nat.add_assoc]
                  exact Nat.add_comm _ _
  | right v ih => cases p with
    | nil => simp [graftOldPath, nativeVertexPath]
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath, ih, Nat.add_assoc]
                  exact Nat.add_comm _ _

theorem graftOldPath_eq_of_not_prefix {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) {p : List FieldStep} (h : ¬ nativeVertexPath v <+: p) :
    graftOldPath v p = p := by
  induction v generalizing p with
  | root T => exact (h (by simp [nativeVertexPath])).elim
  | child v ih => cases p with
    | nil => rfl
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath] at h ⊢
                  exact ih h
  | left v ih => cases p with
    | nil => rfl
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath] at h ⊢
                  exact ih h
  | right v ih => cases p with
    | nil => rfl
    | cons s p => cases s <;> simp [graftOldPath, nativeVertexPath] at h ⊢
                  exact ih h

theorem graftOldPath_at_append {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (p : List FieldStep) :
    graftOldPath v (nativeVertexPath v ++ p) = nativeVertexPath v ++ left :: p := by
  induction v with
  | root T => simp [nativeVertexPath, graftOldPath]
  | child v ih => simp [nativeVertexPath, graftOldPath, ih]
  | left v ih => simp [nativeVertexPath, graftOldPath, ih]
  | right v ih => simp [nativeVertexPath, graftOldPath, ih]

theorem graftFreshPath_length {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) (n : ℕ) :
    (graftFreshPath v n).length = (nativeVertexPath v).length + 1 + n := by
  simp [graftFreshPath, Nat.add_comm, Nat.add_assoc]

end SKUpper
