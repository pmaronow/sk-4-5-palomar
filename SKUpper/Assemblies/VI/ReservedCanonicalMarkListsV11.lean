module
public import SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11
public import SKUpper.Marked.FutureStem

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

def reservedOriginCodeV11 (strict : Bool) : TestedOrigin → TestedOrigin
  | .later => if strict then .later else .earlier
  | x => x

def reservedMarkCodeV11 {v : ℕ} (strict : Bool) (m : HistoryMark v) : TestedOrigin :=
  reservedOriginCodeV11 strict (match m.rank with
    | some w => .drawn m.name w
    | none => if m.name = 0 then .earlier else .later)

def reservedCarryMarkV11 {v w : ℕ} (f : Fin (v+1) → Fin (w+1)) (m : HistoryMark v) : HistoryMark w :=
  ⟨m.name,m.rank,f m.vertex⟩

def reservedMarkFindV11 {v : ℕ} (strict : Bool) (marks : List (HistoryMark v)) (i : Fin (v+1)) :
    Option TestedOrigin :=
  (marks.find? (fun m => decide (m.vertex = i))).map (reservedMarkCodeV11 strict)

theorem reservedComponentClass_originCodeV11 (strict : Bool) (O Q : TestedOrigin)
    (a b : OverlapPart) (p : ProtectedPart) :
    componentClass strict (reservedOriginCodeV11 strict O) (reservedOriginCodeV11 strict Q) a b p =
      componentClass strict O Q a b p := by
  cases strict <;> cases O <;> cases Q <;> cases a <;> cases b <;> cases p <;> rfl

def ReservedMatchedMarksV11 (strict : Bool) {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) : Prop :=
  ∀ i, reservedMarkFindV11 strict H.marks i = reservedMarkFindV11 strict J.marks (R.vertex i)

theorem reservedMarkFind_carryV11 {v w : ℕ} (strict : Bool) (marks : List (HistoryMark v))
    (f : Fin (v+1) → Fin (w+1)) (inj : Function.Injective f) (i : Fin (v+1)) :
    reservedMarkFindV11 strict (marks.map (reservedCarryMarkV11 f)) (f i) =
      reservedMarkFindV11 strict marks i := by
  have h : ((fun m : HistoryMark w => decide (m.vertex = f i)) ∘ reservedCarryMarkV11 f) =
      (fun m : HistoryMark v => decide (m.vertex = i)) := by
    funext m
    change decide (f m.vertex = f i) = decide (m.vertex = i)
    by_cases e : m.vertex = i
    · simp [e]
    · simp [e,show f m.vertex ≠ f i from fun h => e (inj h)]
  unfold reservedMarkFindV11
  rw [List.find?_map,h,Option.map_map]
  rfl

theorem reservedMarkFind_carry_outsideV11 {v w : ℕ}
    (strict : Bool) (marks : List (HistoryMark v)) (f : Fin (v+1) → Fin (w+1)) (i : Fin (w+1))
    (off : ∀ j, f j ≠ i) :
    reservedMarkFindV11 strict (marks.map (reservedCarryMarkV11 f)) i = none := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    unfold reservedMarkFindV11 at *
    rw [List.map_cons, List.find?_cons]
    simp only [reservedCarryMarkV11,off,decide_false,ih]

theorem reservedMarkFind_appendV11 {v : ℕ} (strict : Bool)
    (l r : List (HistoryMark v)) (i : Fin (v+1)) :
    reservedMarkFindV11 strict (l ++ r) i =
      (reservedMarkFindV11 strict l i).or (reservedMarkFindV11 strict r i) := by
  unfold reservedMarkFindV11
  rw [List.find?_append]
  cases l.find? (fun m => decide (m.vertex = i)) <;> rfl

theorem reservedTestedOrigin_codeV11 {k : ℕ} (strict : Bool) (H : HistoryTree k) (ab : Fin k × Fin k) :
    reservedOriginCodeV11 strict (H.testedOrigin ab) =
      (reservedMarkFindV11 strict H.marks (H.testedVertex ab)).getD .unmarked := by
  simp only [HistoryTree.testedOrigin, reservedMarkFindV11]
  cases H.marks.find? (fun m => decide (m.vertex = H.testedVertex ab)) <;> rfl

theorem ReservedAppendRelabelV8.matchedMarks_appendV11 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton} {A : AddressedAppend H} {B : AddressedAppend J}
    (S : ReservedAppendRelabelV8 R A B) (strict : Bool)
    (other : ReservedMatchedMarksV11 strict R)
    {extraA : List (HistoryMark A.after.vertices)} {extraB : List (HistoryMark B.after.vertices)}
    (markA : AppendMarks A extraA) (markB : AppendMarks B extraB)
    (newEq : extraA.map (reservedCarryMarkV11 S.geometry.vertex) = extraB) :
    ReservedMatchedMarksV11 strict S.geometry := by
  intro i
  have incoming :
      reservedMarkFindV11 strict (H.marks.map (reservedCarryMarkV11 A.keep.vertex)) i =
        reservedMarkFindV11 strict (J.marks.map (reservedCarryMarkV11 B.keep.vertex)) (S.geometry.vertex i) := by
    by_cases h : ∃ j, A.keep.vertex j = i
    · obtain ⟨j,rfl⟩ := h
      rw [S.keepVertex, reservedMarkFind_carryV11 strict _ _ (SourceConstruction.keep_vertex_injective A.keep),
        reservedMarkFind_carryV11 strict _ _ (SourceConstruction.keep_vertex_injective B.keep)]
      exact other j
    · have off (j : Fin (H.vertices+1)) : A.keep.vertex j ≠ i := fun he => h ⟨j,he⟩
      have off' (j : Fin (J.vertices+1)) : B.keep.vertex j ≠ S.geometry.vertex i := by
        obtain ⟨a,rfl⟩ := R.vertex.surjective j
        rw [← S.keepVertex]
        exact fun e => off _ (S.geometry.vertex.injective e)
      rw [reservedMarkFind_carry_outsideV11 strict _ _ _ off,
        reservedMarkFind_carry_outsideV11 strict _ _ _ off']
  have am : A.after.marks = (H.marks.map (reservedCarryMarkV11 A.keep.vertex)) ++ extraA := markA.2
  have bm : B.after.marks = (J.marks.map (reservedCarryMarkV11 B.keep.vertex)) ++ extraB := markB.2
  rw [am,bm,reservedMarkFind_appendV11,reservedMarkFind_appendV11,incoming,← newEq,
    reservedMarkFind_carryV11 strict _ _ S.geometry.vertex.injective]

theorem reservedNewChoiceMark_carryV11 {v w v' w' : ℕ} (e : Fin (v+1) ≃ Fin (w+1))
    (vertex : Fin (v'+1) → Fin (w'+1))
    (n m : ℕ) (nm : n = m) (i : Fin (v'+1)) (j : Fin (w'+1)) (ij : vertex i = j)
    (b : AddressChoice v) :
    (newChoiceMark n i b).map (reservedCarryMarkV11 vertex) =
      newChoiceMark m j ((e.sumCongr (e.prodCongr (Equiv.refl ℝ))) b) := by
  subst m
  subst j
  rcases b with k | ⟨k,w⟩
  · rfl
  · rfl

end SKUpper
