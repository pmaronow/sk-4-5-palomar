module
public import SKUpper.Assemblies.VI.ReservedAppendTwoFreshLabelsV9

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace SKUpper

def reservedCanonicalFutureRelabelV9 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (b : AddressChoice H.vertices) (w : ℝ) (hb : legalChoice D H.skeleton b)
    (hw : w ∈ Ioo 0 (1-D.s)) (future : (choiceAddress D H.skeleton b).2 < freeQuantile D w) :
    ReservedAppendRelabelV8 R (F.branch b w) (G.branch (R.rankEquiv b) w) := by
  let A := F.branch b w
  let B := G.branch (R.rankEquiv b) w
  let a := choiceAddress D H.skeleton b
  have ha : legalAddress H.skeleton a := by
    rcases b with j | ⟨j,r⟩
    · exact Or.inl rfl
    · exact hb.2
  have futureB : (choiceAddress D J.skeleton (R.rankEquiv b)).2 < freeQuantile D w :=
    (R.rankLevel D b) ▸ future
  have left := hF.2.2.2.2.1 b w hb hw future
  have right := hG.2.2.2.2.1 (R.rankEquiv b) w ((R.legal_rank_iff D b).2 hb) hw futureB
  let u := left.choose
  let z := left.choose_spec.choose
  let v := right.choose
  let z' := right.choose_spec.choose
  obtain ⟨hu,hOffA,hz,_,hParentA,firstA,secondA,distinctA,coverA,_⟩ := left.choose_spec.choose_spec
  obtain ⟨hv,hOffB,hz',_,hParentB,firstB,secondB,distinctB,coverB,_⟩ := right.choose_spec.choose_spec
  change Located A a u at hu
  change Located B (choiceAddress D J.skeleton (R.rankEquiv b)) v at hv
  rw [← R.address_choice D b] at hv
  let t₀ := A.after.skeleton.terminal A.first
  let t₁ := A.after.skeleton.terminal A.second
  let t₀' := B.after.skeleton.terminal B.first
  let t₁' := B.after.skeleton.terminal B.second
  have zTime : A.after.skeleton.level z = B.after.skeleton.level z' := hz.trans hz'.symm
  have atOne : A.after.skeleton.level z = 1 ↔ B.after.skeleton.level z' = 1 := by rw [zTime]
  have relLeft : OnlyAppendVertices A [a] [z,t₀,t₁] := coverA
  have relRight : OnlyAppendVertices B [R.address a] [z',t₀',t₁'] := by
    rw [R.address_choice]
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
