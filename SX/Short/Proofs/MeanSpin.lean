module
public import SX.Short.Statements.MeanCore
public import ShortMixedRelabel
public import KSitesScalarMask
public import SitesInsideOrder
public import ShortThermalTreeNames

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames

private def tagMap {O : Type} (e : Equiv.Perm ℕ) : Name O → Name O :=
  Sum.map id (Prod.map e id)

private theorem tagMap_injective {O : Type} (e : Equiv.Perm ℕ) :
    Function.Injective (tagMap (O := O) e) := by
  intro x y h
  rcases x with x | ⟨i, u⟩ <;> rcases y with y | ⟨j, v⟩ <;> simp_all [tagMap]

private theorem active_tagMap {O : Type} [Fintype O] (e : Equiv.Perm ℕ) (A B : Finset ℕ)
    (hAB : ∀ k, k ∈ B ↔ e.symm k ∈ A) :
    (active (O := O) A).val.map (tagMap e) = (active (O := O) B).val := by
  refine (Multiset.Nodup.ext ((active (O := O) A).nodup.map (tagMap_injective e))
    (active (O := O) B).nodup).mpr ?_
  intro x
  simp only [Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases y with o | ⟨k, u⟩
    · exact active_original B o
    · have hk : k ∈ A := (active_mark A k u).mp hy
      exact (active_mark B (e k) u).mpr ((hAB (e k)).mpr (by rw [Equiv.symm_apply_apply]; exact hk))
  · intro hx
    rcases x with o | ⟨m, u⟩
    · exact ⟨Sum.inl o, active_original A o, rfl⟩
    · have hm : m ∈ B := (active_mark B m u).mp hx
      refine ⟨Sum.inr (e.symm m, u), (active_mark A (e.symm m) u).mpr ((hAB m).mp hm), ?_⟩
      show Sum.inr (e (e.symm m), u) = Sum.inr (m, u)
      rw [Equiv.apply_symm_apply]

mutual
  private theorem retime_tagMap_tree {O : Type} (e : Equiv.Perm ℕ) (g : ClockLevel → ClockLevel)
      (T : CompactTree (Name O)) :
      (T.rename (tagMap e)).retimeClocks g = (T.retimeClocks g).rename (tagMap e) := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.rename, CompactTree.retimeClocks]
      rw [retime_tagMap_forest e g cs]
  private theorem retime_tagMap_forest {O : Type} (e : Equiv.Perm ℕ) (g : ClockLevel → ClockLevel)
      (cs : CompactForest (Name O)) :
      (cs.rename (tagMap e)).retimeClocks g = (cs.retimeClocks g).rename (tagMap e) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.rename, CompactForest.retimeClocks]
      rw [retime_tagMap_tree e g T, retime_tagMap_forest e g ts]
end

private theorem spin_tagMap {O : Type} [Fintype O] {n : ℕ} (Q : CompactRow n)
    (μ : Paper.ParisiMeasure) (a b : O) (hab : a ≠ b) (e : Equiv.Perm ℕ)
    (T : CompactTree (Name O)) (hO : T.orderedForks)
    (hL : T.labels = (active ({0, 1} : Finset ℕ)).val) :
    SKSharp.Heat.Sites.scalarFactor Q μ (SKSharp.Heat.Sites.pair a b) ({e 0, e 1} : Finset ℕ)
        (T.rename (tagMap e)) =
      SKSharp.Heat.Sites.scalarFactor Q μ (SKSharp.Heat.Sites.pair a b) ({0, 1} : Finset ℕ) T := by
  have hf : Function.Injective (tagMap (O := O) e) := tagMap_injective e
  have he01 : e 0 ≠ e 1 := e.injective.ne (by norm_num)
  have hfwd : T.forward 0 := SKSharp.Heat.Sites.forward 0 T (Deletion.from_strict hO)
  have hR : (T.rename (tagMap e)).labels = (active ({e 0, e 1} : Finset ℕ)).val := by
    rw [CompactTree.rename_labels, hL]
    exact active_tagMap (O := O) e {0, 1} {e 0, e 1} (by intro k; simp [Equiv.symm_apply_eq])
  have hRF : (T.rename (tagMap e)).forward 0 :=
    SKSharp.Heat.Sites.forward_rename (tagMap e) T 0 hfwd
  have hA : SKSharp.Scalar.keepPair (Sum.inl a) (Sum.inl b) ∘ tagMap e =
      SKSharp.Scalar.keepPair (Sum.inl a) (Sum.inl b) :=
    SKSharp.Scalar.keepPair_rename (tagMap e) hf (Sum.inl a) (Sum.inl b)
  have hI : SKSharp.Scalar.keepPair (mark (O := O) (e 0) false) (mark (e 0) true) ∘ tagMap e =
      SKSharp.Scalar.keepPair (mark (O := O) 0 false) (mark 0 true) :=
    SKSharp.Scalar.keepPair_rename (tagMap e) hf (mark (O := O) 0 false) (mark 0 true)
  have hJ : SKSharp.Scalar.keepPair (mark (O := O) (e 1) false) (mark (e 1) true) ∘ tagMap e =
      SKSharp.Scalar.keepPair (mark (O := O) 1 false) (mark 1 true) :=
    SKSharp.Scalar.keepPair_rename (tagMap e) hf (mark (O := O) 1 false) (mark 1 true)
  rw [SKSharp.Heat.Sites.scalarFactor_two_selected Q μ a b hab (e 0) (e 1) he01 (T.rename (tagMap e))
      hRF hR,
    SKSharp.Heat.Sites.scalarFactor_two_selected Q μ a b hab 0 1 (by norm_num) T hfwd hL,
    retime_tagMap_tree, SKSharp.Scalar.scalarThreeConnected_rename, hA, hI, hJ]

public theorem MeanSpin : SKSharp.Mean.SpinStatement := by
  intro s n x f e T hO hL
  exact spin_tagMap (O := JointName 0) f.Q x.D.profile.val (none, false) (none, true)
    (by decide) e T hO hL

end SKSharp.Short.Proofs
