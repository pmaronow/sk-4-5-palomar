module
public import SKUpper.Assemblies.VI.ReservedAppendTwoFreshLabelsV9

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

def reservedTwoOldSiteRelabelV9 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (A : AddressedAppend H) (B : AddressedAppend J)
    (a b : TreeAddress H.vertices) (ha : legalAddress H.skeleton a) (hb : legalAddress H.skeleton b)
    (u v : Fin (A.after.vertices+1)) (u' v' : Fin (B.after.vertices+1))
    (hu : Located A a u) (hv : Located A b v) (hu' : Located B (R.address a) u') (hv' : Located B (R.address b) v')
    (firstA : FreshExit A u A.first) (secondA : FreshExit A v A.second)
    (firstB : FreshExit B u' B.first) (secondB : FreshExit B v' B.second)
    (distinctA : DistinctExitFields A u v) (distinctB : DistinctExitFields B u' v')
    (coverA : OnlyAppendVertices A [a,b] [A.after.skeleton.terminal A.first,A.after.skeleton.terminal A.second])
    (coverB : OnlyAppendVertices B [R.address a,R.address b]
      [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]) :
    ReservedAppendRelabelV8 R A B := by
  let t₀ := A.after.skeleton.terminal A.first
  let t₁ := A.after.skeleton.terminal A.second
  let t₀' := B.after.skeleton.terminal B.first
  let t₁' := B.after.skeleton.terminal B.second
  let e (n : Fin 2) : Fin (A.after.vertices+1) := ![t₀,t₁] n
  let e' (n : Fin 2) : Fin (B.after.vertices+1) := ![t₀',t₁'] n
  have hlegal : ∀ c ∈ [a,b], legalAddress H.skeleton c := by
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  have pairExit {c : TreeAddress H.vertices} {x : Fin (A.after.vertices+1)} {y : Fin (B.after.vertices+1)}
      {i : Fin A.arity} {j : Fin B.arity}
      (hc : c ∈ [a,b]) (hx : Located A c x) (hy : Located B (R.address c) y)
      (f : FreshExit A x i) (g : FreshExit B y j) :
      (∃ d ∈ [a,b], Located A d (A.after.skeleton.terminal i) ∧
        Located B (R.address d) (B.after.skeleton.terminal j)) ∨
        (OutsideOld A (A.after.skeleton.terminal i) ∧ OutsideOld B (B.after.skeleton.terminal j)) := by
    have he : A.after.skeleton.level x = B.after.skeleton.level y :=
      (reservedLocated_levelV8 (hlegal c hc) hx).trans
        (reservedLocated_levelV8 ((R.legal_address_iff c).2 (hlegal c hc)) hy).symm
    have f' := f.2
    have g' := g.2
    by_cases top : A.after.skeleton.level x = 1
    · rw [ite_eq_left top] at f'
      rw [ite_eq_left (he.symm.trans top)] at g'
      exact Or.inl ⟨c,hc,f'.symm ▸ hx,g'.symm ▸ hy⟩
    · rw [ite_eq_right top] at f'
      rw [ite_eq_right (fun ht => top (he.trans ht))] at g'
      exact Or.inr ⟨f'.2.2,g'.2.2⟩
  have pair (n : Fin 2) :
      (∃ c ∈ [a,b], Located A c (e n) ∧ Located B (R.address c) (e' n)) ∨
      (OutsideOld A (e n) ∧ OutsideOld B (e' n)) := by
    fin_cases n
    · exact pairExit (by simp) hu hu' firstA firstB
    · exact pairExit (by simp) hv hv' secondA secondB
  have outsideRight (n : Fin 2) (h : OutsideOld A (e n)) : OutsideOld B (e' n) := by
    rcases pair n with ⟨c,hc,hl,_⟩ | ⟨_,hr⟩
    · exact (h c (hlegal c hc) hl).elim
    · exact hr
  have childDistinctA (h : OutsideOld A t₀) : t₀ ≠ t₁ := by
    intro eq
    have hq := firstA.2
    rw [ite_eq_left (distinctA eq).2] at hq
    change t₀ = u at hq
    exact h a ha (hq.symm ▸ hu)
  have childDistinctB (h : OutsideOld B t₀') : t₀' ≠ t₁' := by
    intro eq
    have hq := firstB.2
    rw [ite_eq_left (distinctB eq).2] at hq
    change t₀' = u' at hq
    exact h (R.address a) ((R.legal_address_iff a).2 ha) (hq.symm ▸ hu')
  let S : ReservedAppendCandidateCoverV9 R A B :=
    { sites := [a,b]
      legal := hlegal
      leftSite := by
        intro c hc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨u,hu⟩
        · exact ⟨v,hv⟩
      rightSite := by
        intro c hc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨u',hu'⟩
        · exact ⟨v',hv'⟩
      count := 2
      leftExtra := e
      rightExtra := e'
      coverLeft := by change OnlyAppendVertices A [a,b] [t₀,t₁]; exact coverA
      coverRight := by change OnlyAppendVertices B [R.address a,R.address b] [t₀',t₁']; exact coverB
      siteOrOutside := pair
      repeats := by
        intro n m hn hm
        fin_cases n <;> fin_cases m
        · exact ⟨fun _ => rfl,fun _ => rfl⟩
        · exact iff_of_false (childDistinctA hn) (childDistinctB (outsideRight _ hn))
        · exact iff_of_false (childDistinctA hm).symm (childDistinctB (outsideRight _ hm)).symm
        · exact ⟨fun _ => rfl,fun _ => rfl⟩ }
  have level (n : Fin 2) : A.after.skeleton.level (e n) = B.after.skeleton.level (e' n) := by
    fin_cases n
    · exact (A.after.skeleton.ends A.first).trans (B.after.skeleton.ends B.first).symm
    · exact (A.after.skeleton.ends A.second).trans (B.after.skeleton.ends B.second).symm
  have exitParent {c : TreeAddress H.vertices} {x : Fin (A.after.vertices+1)} {y : Fin (B.after.vertices+1)}
      {i : Fin A.arity} {j : Fin B.arity}
      (hc : legalAddress H.skeleton c) (hx : Located A c x) (hy : Located B (R.address c) y)
      (f : FreshExit A x i) (g : FreshExit B y j) (hoff : OutsideOld A (A.after.skeleton.terminal i)) :
      S.Rel (A.after.skeleton.parent (A.after.skeleton.terminal i))
        (B.after.skeleton.parent (B.after.skeleton.terminal j)) := by
    have he : A.after.skeleton.level x = B.after.skeleton.level y :=
      (reservedLocated_levelV8 hc hx).trans
        (reservedLocated_levelV8 ((R.legal_address_iff c).2 hc) hy).symm
    have f' := f.2
    have g' := g.2
    have notTop : A.after.skeleton.level x ≠ 1 := by
      intro ht
      rw [ite_eq_left ht] at f'
      exact hoff c hc (f'.symm ▸ hx)
    rw [ite_eq_right notTop] at f'
    rw [ite_eq_right (fun ht => notTop (he.trans ht))] at g'
    rw [f'.2.1,g'.2.1]
    exact Or.inl ⟨c,hc,hx,hy⟩
  refine S.twoFreshRelabel firstA.1 secondA.1 firstB.1 secondB.1 (fun n _ => level n) ?_
    (Or.inr ⟨0,rfl,rfl⟩) (Or.inr ⟨1,rfl,rfl⟩)
  intro n hoff
  fin_cases n
  · exact exitParent ha hu hu' firstA firstB hoff
  · exact exitParent hb hv hv' secondA secondB hoff

end SKUpper
