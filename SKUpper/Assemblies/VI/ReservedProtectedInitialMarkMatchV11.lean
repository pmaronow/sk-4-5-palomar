module
public import SKUpper.Assemblies.VI.ReservedCanonicalMarkListsV11

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

private theorem list_two_namedV11 {α : Type} (a b : α) (ne : a ≠ b) (xs : List α)
    (only : ∀ x ∈ xs, x = a ∨ x = b) (ma : a ∈ xs) (mb : b ∈ xs) (unique : xs.Nodup) :
    xs = [a,b] ∨ xs = [b,a] := by
  have one {x : α} (tail : List α) (vals : ∀ y ∈ tail, y = x) (present : x ∈ tail)
      (nodup : tail.Nodup) : tail = [x] := by
    cases tail with
    | nil => exact (List.not_mem_nil present).elim
    | cons y ys =>
      have eq : y = x := vals y (by simp)
      subst y
      cases ys with
      | nil => rfl
      | cons z zs =>
        have hz : z = x := vals z (by simp)
        subst z
        exact ((List.nodup_cons.mp nodup).1 (by simp)).elim
  cases xs with
  | nil => exact (List.not_mem_nil ma).elim
  | cons y ys =>
    rcases only y (by simp) with hy | hy
    · subst y
      have nd := List.nodup_cons.mp unique
      have tail := one ys (fun z hz => (only z (List.mem_cons_of_mem _ hz)).resolve_left
        (fun eq => nd.1 (eq ▸ hz))) ((List.mem_cons.mp mb).resolve_left ne.symm) nd.2
      exact Or.inl (congrArg (a :: ·) tail)
    · subst y
      have nd := List.nodup_cons.mp unique
      have tail := one ys (fun z hz => (only z (List.mem_cons_of_mem _ hz)).resolve_right
        (fun eq => nd.1 (eq ▸ hz))) ((List.mem_cons.mp ma).resolve_left ne) nd.2
      exact Or.inr (congrArg (b :: ·) tail)

private theorem twoMarkFindV11 {v : ℕ} (strict : Bool) (H : List (HistoryMark v))
    (a b : HistoryMark v) (xs : H = [a,b] ∨ H = [b,a])
    (same : a.vertex = b.vertex → reservedMarkCodeV11 strict a = reservedMarkCodeV11 strict b)
    (i : Fin (v+1)) :
    reservedMarkFindV11 strict H i =
      if a.vertex = i then some (reservedMarkCodeV11 strict a)
      else if b.vertex = i then some (reservedMarkCodeV11 strict b) else none := by
  rcases xs with rfl | rfl
  · by_cases ha : a.vertex = i <;> by_cases hb : b.vertex = i <;>
      simp [reservedMarkFindV11,ha,hb]
  · by_cases ha : a.vertex = i
    · by_cases hb : b.vertex = i
      · simp [reservedMarkFindV11,ha,hb,same (ha.trans hb.symm)]
      · simp [reservedMarkFindV11,ha,hb]
    · by_cases hb : b.vertex = i <;> simp [reservedMarkFindV11,ha,hb]

private theorem protectedNativeNamedPathsV11 {p q : Level} {H : HistoryTree 4}
    (orig : IsProtectedOriginal p q H.original) :
    H.testedVertex (0,2) = (H.contraction.point [.advance]).1 ∧
      H.testedVertex (0,1) = (H.contraction.point [.advance,.left,.advance]).1 := by
  obtain ⟨h,eq⟩ := orig
  have a : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 2) = [.advance] := by
    rw [eq]
    rfl
  have b : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) = [.advance,.left,.advance] := by
    rw [eq]
    rfl
  exact ⟨by simp only [HistoryTree.testedVertex,a],by simp only [HistoryTree.testedVertex,b]⟩

theorem reservedProtectedInitialMarkMatchV11 {D : Trial} {p q : Level}
    (A B : protectedAppendsChoice D p q)
    (R : ReservedSkeletonRelabelV7 A.val.base.skeleton B.val.base.skeleton)
    (names : ∀ i, R.spin i = i) (strict : Bool) (sep : strict = true → q < p) :
    ReservedMatchedMarksV11 strict R ∧ A.val.base.nextMark = B.val.base.nextMark := by
  let H := A.val.base
  let J := B.val.base
  obtain ⟨a,ha,an,ar,ap⟩ := A.property.2.1
  obtain ⟨b,hb,bn,br,bp⟩ := A.property.2.2.1
  obtain ⟨a',ha',an',ar',ap'⟩ := B.property.2.1
  obtain ⟨b',hb',bn',br',bp'⟩ := B.property.2.2.1
  have m {G : HistoryTree 4} {a b : HistoryMark G.vertices} (hn : G.nextMark = 2)
      (ha : a ∈ G.marks) (hb : b ∈ G.marks) (an : a.name = 0) (bn : b.name = 1) :
      G.marks = [a,b] ∨ G.marks = [b,a] := by
    apply list_two_namedV11 a b
      (fun e => (by decide : (0 : ℕ) ≠ 1) (an.symm.trans ((congrArg HistoryMark.name e).trans bn)))
      G.marks _ ha hb G.marksNodup
    intro x hx
    have h := G.marksBelow x hx
    rw [hn] at h
    have xname : x.name = 0 ∨ x.name = 1 := by omega
    exact xname.imp (fun he => G.marksNamed x hx a ha (he.trans an.symm))
      (fun he => G.marksNamed x hx b hb (he.trans bn.symm))
  have gh := protectedNativeNamedPathsV11 A.property.1
  have gj := protectedNativeNamedPathsV11 B.property.1
  have early : R.vertex a.vertex = a'.vertex := by
    have eq := R.testedVertex_eq 0 2
    rw [names,names,gh.1,gj.1,ap,ap'] at eq
    exact eq
  have late : R.vertex b.vertex = b'.vertex := by
    have eq := R.testedVertex_eq 0 1
    rw [names,names,gh.2,gj.2,bp,bp'] at eq
    exact eq
  have sided {G : HistoryTree 4} (orig : IsProtectedOriginal p q G.original)
      {a b : HistoryMark G.vertices}
      (a0 : G.contraction.point [.advance] = (a.vertex,G.skeleton.level a.vertex))
      (b0 : G.contraction.point [.advance,.left,.advance] = (b.vertex,G.skeleton.level b.vertex))
      (hqp : q < p) : a.vertex ≠ b.vertex := by
    intro eq
    obtain ⟨h,hiso⟩ := orig
    have ha : fieldNodeDepth G.original.tree [.advance] = some 2 := by rw [hiso]; rfl
    have hb : fieldNodeDepth G.original.tree [.advance,.left,.advance] = some 1 := by rw [hiso]; rfl
    have atQ := (G.contraction.location _ _ ha).2
    have atP := (G.contraction.location _ _ hb).2
    rw [a0,hiso] at atQ
    rw [b0,hiso] at atP
    exact hqp.ne (atQ.symm.trans ((congrArg G.skeleton.level eq).trans atP))
  have consistent (eq : a.vertex = b.vertex) : reservedMarkCodeV11 strict a = reservedMarkCodeV11 strict b := by
    cases hs : strict
    · simp [reservedMarkCodeV11,reservedOriginCodeV11,an,bn,ar,br]
    · exact (sided A.property.1 ap bp (sep hs) eq).elim
  have consistent' (eq : a'.vertex = b'.vertex) : reservedMarkCodeV11 strict a' = reservedMarkCodeV11 strict b' := by
    cases hs : strict
    · simp [reservedMarkCodeV11,reservedOriginCodeV11,an',bn',ar',br']
    · exact (sided B.property.1 ap' bp' (sep hs) eq).elim
  refine ⟨?_, A.property.2.2.2.trans B.property.2.2.2.symm⟩
  intro i
  rw [twoMarkFindV11 strict _ a b (m A.property.2.2.2 ha hb an bn) consistent,
    twoMarkFindV11 strict _ a' b' (m B.property.2.2.2 ha' hb' an' bn') consistent',
    ← early, ← late]
  simp only [R.vertex.apply_eq_iff_eq]
  simp [reservedMarkCodeV11,an,bn,an',bn',ar,br,ar',br']

end SKUpper
