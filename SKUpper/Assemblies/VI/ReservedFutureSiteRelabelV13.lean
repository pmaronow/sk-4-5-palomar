module
public import SKUpper.Assemblies.VI.ReservedAppendFutureRelabelV9

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

def reservedFutureSiteRelabelV13 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (A : AddressedAppend H)
    (B : AddressedAppend J) (a : TreeAddress H.vertices) (ha : legalAddress H.skeleton a)
    (u z : Fin (A.after.vertices+1)) (v z' : Fin (B.after.vertices+1))
    (hu : Located A a u) (hv : Located B (R.address a) v)
    (hOffA : OutsideOld A z) (hOffB : OutsideOld B z')
    (r : Level) (hz : A.after.skeleton.level z = r) (hz' : B.after.skeleton.level z' = r)
    (hParentA : A.after.skeleton.parent z = u) (hParentB : B.after.skeleton.parent z' = v)
    (firstA : FreshExit A z A.first) (secondA : FreshExit A z A.second)
    (firstB : FreshExit B z' B.first) (secondB : FreshExit B z' B.second)
    (distinctA : DistinctExitFields A z z) (distinctB : DistinctExitFields B z' z')
    (coverA : OnlyAppendVertices A [a] [z,A.after.skeleton.terminal A.first,A.after.skeleton.terminal A.second])
    (coverB : OnlyAppendVertices B [R.address a] [z',B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]) :
    ReservedAppendRelabelV8 R A B := by
  let t₀ := A.after.skeleton.terminal A.first
  let t₁ := A.after.skeleton.terminal A.second
  let t₀' := B.after.skeleton.terminal B.first
  let t₁' := B.after.skeleton.terminal B.second
  have zTime : A.after.skeleton.level z = B.after.skeleton.level z' := hz.trans hz'.symm
  have atOne : A.after.skeleton.level z = 1 ↔ B.after.skeleton.level z' = 1 := by rw [zTime]
  have relLeft : OnlyAppendVertices A [a] [z,t₀,t₁] := coverA
  have relRight : OnlyAppendVertices B [R.address a] [z',t₀',t₁'] := by
    exact coverB
  let e (n : Fin 3) : Fin (A.after.vertices+1) := ![z,t₀,t₁] n
  let e' (n : Fin 3) : Fin (B.after.vertices+1) := ![z',t₀',t₁'] n
  have exitShape {a : ℕ} {T : HistoryTree a} {X : AddressedAppend T}
      {y : Fin (X.after.vertices+1)} {j : Fin X.arity} (off : OutsideOld X y) (hx : FreshExit X y j) :
      OutsideOld X (X.after.skeleton.terminal j) := by
    have h := hx.2
    by_cases ht : X.after.skeleton.level y = 1
    · rw [ite_eq_left ht] at h
      exact h.symm ▸ off
    · rw [ite_eq_right ht] at h
      exact h.2.2
  have allOutside (n : Fin 3) : OutsideOld A (e n) ∧ OutsideOld B (e' n) := by
    fin_cases n
    · exact ⟨hOffA,hOffB⟩
    · exact ⟨exitShape hOffA firstA,exitShape hOffB firstB⟩
    · exact ⟨exitShape hOffA secondA,exitShape hOffB secondB⟩
  have distinctStem {a : ℕ} {T : HistoryTree a} (X : AddressedAppend T)
      {y : Fin (X.after.vertices+1)} (hy : X.after.skeleton.level y ≠ 1)
      (dist : DistinctExitFields X y y) :
      Function.Injective (fun n : Fin 3 => ![y, X.after.skeleton.terminal X.first,
        X.after.skeleton.terminal X.second] n) := by
    have h₀ : y ≠ X.after.skeleton.terminal X.first := fun eq => hy (eq.symm ▸ X.after.skeleton.ends X.first)
    have h₁ : y ≠ X.after.skeleton.terminal X.second := fun eq => hy (eq.symm ▸ X.after.skeleton.ends X.second)
    have h₂ : X.after.skeleton.terminal X.first ≠ X.after.skeleton.terminal X.second :=
      fun eq => hy (dist eq).2
    intro n m h
    fin_cases n <;> fin_cases m
    all_goals first | rfl | exact (h₀ h).elim | exact (h₁ h).elim | exact (h₂ h).elim |
      exact (h₀ h.symm).elim | exact (h₁ h.symm).elim | exact (h₂ h.symm).elim
  let S : ReservedAppendCandidateCoverV9 R A B :=
    { sites := [a]
      legal := by simpa using ha
      leftSite := by simpa using ⟨u,hu⟩
      rightSite := by simpa using ⟨v,hv⟩
      count := 3
      leftExtra := e
      rightExtra := e'
      coverLeft := by
        change OnlyAppendVertices A [a] [z,t₀,t₁]
        exact relLeft
      coverRight := by
        change OnlyAppendVertices B [R.address a] [z',t₀',t₁']
        exact relRight
      siteOrOutside := fun n => Or.inr (allOutside n)
      repeats := by
        intro n m _ _
        by_cases h : A.after.skeleton.level z = 1
        · have l₀ := firstA.2
          have l₁ := secondA.2
          have r₀ := firstB.2
          have r₁ := secondB.2
          rw [ite_eq_left h] at l₀ l₁
          rw [ite_eq_left (atOne.mp h)] at r₀ r₁
          change t₀ = z at l₀
          change t₁ = z at l₁
          change t₀' = z' at r₀
          change t₁' = z' at r₁
          have el (n : Fin 3) : e n = z := by fin_cases n <;> first | rfl | exact l₀ | exact l₁
          have er (n : Fin 3) : e' n = z' := by fin_cases n <;> first | rfl | exact r₀ | exact r₁
          simp only [el,er]
        · have l := distinctStem A h distinctA
          have r := distinctStem B (fun he => h (atOne.mpr he)) distinctB
          exact ⟨fun he => congrArg e' (l he),fun he => congrArg e (r he)⟩ }
  have sameLevel (n : Fin 3) : A.after.skeleton.level (e n) = B.after.skeleton.level (e' n) := by
    fin_cases n
    · exact zTime
    · exact (A.after.skeleton.ends A.first).trans (B.after.skeleton.ends B.first).symm
    · exact (A.after.skeleton.ends A.second).trans (B.after.skeleton.ends B.second).symm
  have oldPar : S.Rel (A.after.skeleton.parent z) (B.after.skeleton.parent z') := by
    change A.after.skeleton.parent z = u at hParentA
    change B.after.skeleton.parent z' = v at hParentB
    rw [hParentA,hParentB]
    exact Or.inl ⟨a,ha,hu,hv⟩
  have stem : S.Rel z z' := Or.inr ⟨0,rfl,rfl⟩
  have exitParent {i : Fin A.arity} {j : Fin B.arity}
      (l : FreshExit A z i) (r : FreshExit B z' j) :
      S.Rel (A.after.skeleton.parent (A.after.skeleton.terminal i))
        (B.after.skeleton.parent (B.after.skeleton.terminal j)) := by
    have l' := l.2
    have r' := r.2
    by_cases h : A.after.skeleton.level z = 1
    · rw [ite_eq_left h] at l'
      rw [ite_eq_left (atOne.mp h)] at r'
      rw [l',r']
      exact oldPar
    · rw [ite_eq_right h] at l'
      rw [ite_eq_right (fun he => h (atOne.mpr he))] at r'
      rw [l'.2.1,r'.2.1]
      exact stem
  refine S.twoFreshRelabel firstA.1 secondA.1 firstB.1 secondB.1 (fun n _ => sameLevel n) ?_
    (Or.inr ⟨1,rfl,rfl⟩) (Or.inr ⟨2,rfl,rfl⟩)
  intro n _
  fin_cases n
  · exact oldPar
  · exact exitParent firstA firstB
  · exact exitParent secondA secondB

end SKUpper
