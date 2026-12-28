module
public import SX.EarlyLong.Statements.Cubic
public import UQScalarSingleton

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL

private theorem bool_ite_split (p r : Bool) (h : (p && r) = false) :
    (if (p || r) = true then (1:ℕ) else 0) =
      (if p = true then 1 else 0) + (if r = true then 1 else 0) := by
  cases p <;> cases r <;> simp_all

private theorem cube_uniq {A : Finset ℕ} {S : Multiset CubicName}
    (hm : ∀ i ∈ A, (SKSharp.Heat.MarkedNames.mark i false ∈ S ↔
      SKSharp.Heat.MarkedNames.mark i true ∉ S))
    (j : ℕ) (hjA : j ∈ A) (c c' : Bool)
    (h1 : SKSharp.Heat.MarkedNames.mark j c ∈ S)
    (h2 : SKSharp.Heat.MarkedNames.mark j c' ∈ S) : c = c' := by
  have hiff := hm j hjA
  cases c <;> cases c'
  · rfl
  · exact (hiff.1 h1 h2).elim
  · exact (hiff.1 h2 h1).elim
  · rfl

private theorem cube_count (A J : Finset ℕ) (b : Bool) (S : Multiset CubicName)
    (hS : S.Nodup)
    (hL : (Sum.inl cubeLeft : CubicName) ∈ S ↔ (Sum.inl cubeRight : CubicName) ∈ S)
    (hm : ∀ i ∈ A, (SKSharp.Heat.MarkedNames.mark i false ∈ S ↔
      SKSharp.Heat.MarkedNames.mark i true ∉ S))
    (hJ : J ⊆ A) (hodd : Odd J.card) :
    Odd (S.filter (fun x => SKSharp.Heat.Sites.siteMask cubeLeft cubeRight b J x = true)).card := by
  have hcard : (S.filter (fun x => SKSharp.Heat.Sites.siteMask cubeLeft cubeRight b J x = true)).card =
      (S.toFinset.filter (fun x => SKSharp.Heat.Sites.siteMask cubeLeft cubeRight b J x = true)).card := by
    rw [← Multiset.toFinset_card_of_nodup
        (Multiset.Nodup.filter (fun x => SKSharp.Heat.Sites.siteMask cubeLeft cubeRight b J x = true) hS),
      Multiset.toFinset_filter]
  have memF : ∀ x : CubicName, x ∈ S.toFinset ↔ x ∈ S := fun x => Multiset.mem_toFinset
  rw [hcard]
  generalize S.toFinset = F at memF ⊢
  have excl : ∀ x : CubicName,
      ((b && SKSharp.Scalar.keepPair (Sum.inl cubeLeft : CubicName) (Sum.inl cubeRight : CubicName) x) &&
        SKSharp.Heat.Sites.siteMarkMask J x) = false := by
    intro x
    rcases x with o | ⟨j, c⟩
    · simp [SKSharp.Heat.Sites.siteMarkMask]
    · simp [SKSharp.Scalar.keepPair]
  have key : ∀ x : CubicName,
      (if SKSharp.Heat.Sites.siteMask cubeLeft cubeRight b J x = true then (1:ℕ) else 0) =
        (if (b && SKSharp.Scalar.keepPair (Sum.inl cubeLeft : CubicName) (Sum.inl cubeRight : CubicName) x) = true
          then 1 else 0) +
        (if SKSharp.Heat.Sites.siteMarkMask J x = true then 1 else 0) := by
    intro x
    unfold SKSharp.Heat.Sites.siteMask
    exact bool_ite_split _ _ (excl x)
  have hsplit : (F.filter (fun x => SKSharp.Heat.Sites.siteMask cubeLeft cubeRight b J x = true)).card =
      (F.filter (fun x => (b && SKSharp.Scalar.keepPair (Sum.inl cubeLeft : CubicName)
        (Sum.inl cubeRight : CubicName) x) = true)).card +
      (F.filter (fun x => SKSharp.Heat.Sites.siteMarkMask J x = true)).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact key x
  have hM : (F.filter (fun x => SKSharp.Heat.Sites.siteMarkMask J x = true)).card = J.card := by
    refine Finset.card_nbij (Sum.elim (fun _ => (0:ℕ)) (fun p : ℕ × Bool => p.1)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      obtain ⟨_, hxm⟩ := hx
      rcases x with o | ⟨j, c⟩
      · simp [SKSharp.Heat.Sites.siteMarkMask] at hxm
      · simpa [SKSharp.Heat.Sites.siteMarkMask] using hxm
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, memF] at hx hy
      obtain ⟨hxS, hxm⟩ := hx
      obtain ⟨hyS, hym⟩ := hy
      rcases x with o | ⟨j, c⟩
      · simp [SKSharp.Heat.Sites.siteMarkMask] at hxm
      rcases y with o' | ⟨j', c'⟩
      · simp [SKSharp.Heat.Sites.siteMarkMask] at hym
      simp at hxy
      subst j'
      have hjA : j ∈ A := hJ (by simpa [SKSharp.Heat.Sites.siteMarkMask] using hxm)
      have hc := cube_uniq hm j hjA c c' hxS hyS
      rw [hc]
    · intro i hi
      have hiJ : i ∈ J := Finset.mem_coe.mp hi
      have hiA : i ∈ A := hJ hiJ
      by_cases hP : SKSharp.Heat.MarkedNames.mark i false ∈ S
      · refine ⟨Sum.inr (i, false), Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨(memF _).mpr hP, ?_⟩), rfl⟩
        simpa [SKSharp.Heat.Sites.siteMarkMask] using hiJ
      · have hQ : SKSharp.Heat.MarkedNames.mark i true ∈ S := by
          by_contra hQ
          exact hP ((hm i hiA).2 hQ)
        refine ⟨Sum.inr (i, true), Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨(memF _).mpr hQ, ?_⟩), rfl⟩
        simpa [SKSharp.Heat.Sites.siteMarkMask] using hiJ
  have hO : Even (F.filter (fun x => (b && SKSharp.Scalar.keepPair (Sum.inl cubeLeft : CubicName)
      (Sum.inl cubeRight : CubicName) x) = true)).card := by
    have hne : (Sum.inl cubeLeft : CubicName) ≠ Sum.inl cubeRight := by
      intro h
      have hp : cubeLeft = cubeRight := Sum.inl.inj h
      have hsnd := congrArg Prod.snd hp
      change false = true at hsnd
      cases hsnd
    cases b
    · simp
    · by_cases h : (Sum.inl cubeLeft : CubicName) ∈ S
      · have hR : (Sum.inl cubeRight : CubicName) ∈ S := hL.mp h
        have hset : F.filter (fun x => (true && SKSharp.Scalar.keepPair (Sum.inl cubeLeft : CubicName)
            (Sum.inl cubeRight : CubicName) x) = true) =
            {Sum.inl cubeLeft, Sum.inl cubeRight} := by
          ext x
          simp only [Finset.mem_filter, Bool.true_and, SKSharp.Scalar.keepPair_iff,
            Finset.mem_insert, Finset.mem_singleton, memF]
          constructor
          · exact fun hx => hx.2
          · rintro (rfl | rfl)
            · exact ⟨h, Or.inl rfl⟩
            · exact ⟨hR, Or.inr rfl⟩
        rw [hset, Finset.card_pair hne]
        exact even_two
      · have hempty : F.filter (fun x => (true && SKSharp.Scalar.keepPair (Sum.inl cubeLeft : CubicName)
            (Sum.inl cubeRight : CubicName) x) = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hP
          rw [memF] at hx
          simp only [Bool.true_and, SKSharp.Scalar.keepPair_iff, Finset.mem_insert,
            Finset.mem_singleton] at hP
          rcases hP with rfl | rfl
          · exact h hx
          · exact h (hL.mpr hx)
        rw [hempty, Finset.card_empty]
        exact ⟨0, rfl⟩
  rw [hsplit, hM]
  exact hO.add_odd hodd

public theorem CubicMask : SKSharp.EL.CubicMaskStatement := by
  unfold SKSharp.EL.CubicMaskStatement
  intro A B hB b J hJ hodd
  unfold SKSharp.EL.cubeSide at hB
  obtain ⟨hnd, hL, hm⟩ := hB
  unfold SKSharp.EL.cubeOdd
  rw [SKSharp.UpperFlank.selectTreeMarks_labels]
  exact cube_count A J b B.labels hnd hL hm hJ hodd

end SKSharp.EarlyLong.Proofs
