module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL
open SKUpper
open SKSharp.Heat.Placement
open SKSharp.Heat.Sites
open scoped Classical

set_option maxHeartbeats 400000

private lemma eVar_le_of_lip (S : Set Paper.Overlap) (f g : Paper.Overlap → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hg : ∀ x ∈ S, 0 ≤ g x ∧ g x ≤ 1)
    (hfg : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → |f y - f x| ≤ C * (g y - g x)) :
    eVariationOn f S ≤ ENNReal.ofReal C := by
  apply iSup_le
  rintro ⟨n, ⟨u, u_mono, u_mem⟩⟩
  have hreal : ∑ i ∈ Finset.range n, |f (u (i+1)) - f (u i)| ≤ C := by
    calc ∑ i ∈ Finset.range n, |f (u (i+1)) - f (u i)|
        ≤ ∑ i ∈ Finset.range n, C * (g (u (i+1)) - g (u i)) :=
          Finset.sum_le_sum fun i _ => hfg _ (u_mem i) _ (u_mem (i+1)) (u_mono (Nat.le_succ i))
      _ = C * (g (u n) - g (u 0)) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_range_sub (fun i => g (u i)) n
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left
          (by linarith [(hg _ (u_mem n)).2, (hg _ (u_mem 0)).1]) hC
      _ = C := mul_one C
  calc ∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))
      = ∑ i ∈ Finset.range n, ENNReal.ofReal |f (u (i+1)) - f (u i)| :=
        Finset.sum_congr rfl fun i _ => by rw [edist_dist, Real.dist_eq]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, |f (u (i+1)) - f (u i)|) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hreal

private lemma capBeta_mono {b β : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (n m : ℕ) :
    SKSharp.Scalar.scalarMovingSlopeCap b n m ≤ SKSharp.Scalar.scalarMovingSlopeCap β n m := by
  unfold SKSharp.Scalar.scalarMovingSlopeCap SKSharp.Scalar.scalarTreeSlopeCap
  have h2 : b^2 ≤ β^2 := pow_le_pow_left₀ hb hbβ 2
  have hE : Real.exp (b^2) ≤ Real.exp (β^2) := Real.exp_le_exp.mpr h2
  have hEb : 0 ≤ Real.exp (b^2) := (Real.exp_pos _).le
  have hEp : (Real.exp (b^2))^m ≤ (Real.exp (β^2))^m := pow_le_pow_left₀ hEb hE m
  have hT : (m:ℝ) * (Real.exp (b^2))^m ≤ (m:ℝ) * (Real.exp (β^2))^m :=
    mul_le_mul_of_nonneg_left hEp (Nat.cast_nonneg m)
  have hX : (m:ℝ) * (Real.exp (b^2))^m * Real.exp (b^2)
      ≤ (m:ℝ) * (Real.exp (β^2))^m * Real.exp (β^2) :=
    mul_le_mul hT hE hEb (by positivity)
  have hS : ((m:ℝ) * (Real.exp (b^2))^m * Real.exp (b^2))^2
      ≤ ((m:ℝ) * (Real.exp (β^2))^m * Real.exp (β^2))^2 :=
    pow_le_pow_left₀ (by positivity) hX 2
  have hN : (n:ℝ)^2 * ((m:ℝ) * (Real.exp (b^2))^m * Real.exp (b^2))^2
      ≤ (n:ℝ)^2 * ((m:ℝ) * (Real.exp (β^2))^m * Real.exp (β^2))^2 :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  exact mul_le_mul (by linarith) hN (by positivity) (by positivity)

private lemma marks_length_two {O : Type} (i : ℕ) :
    (SKSharp.Heat.MarkedNames.marks (O := O) i).length = 2 := by
  simp [SKSharp.Heat.MarkedNames.marks]

private lemma birth_avoids (r : SKSharp.EL.MixRoute) (hv : r.Valid) :
    r.birth ≠ 0 ∧ r.birth ≠ 1 ∧ r.birth ≠ r.pivot := by
  obtain ⟨z, hz, he⟩ :=
    List.mem_map.mp ((freeSlots_sub r.valid).subset hv.mem)
  have h0 : z.2 ≠ 0 := (r.template.fresh.2 z hz).1
  have h1 : z.2 ≠ 1 := r.template.slots_top z hz
  refine ⟨?_, ?_, r.different⟩
  · rw [← he]; exact h0
  · rw [← he]; exact h1

private lemma unique_birth (r : SKSharp.EL.MixRoute) (hv : r.Valid) :
    r.path.tree.windowForks {r.birth} = r.birth ::ₘ 0 := by
  have hT : Multiset.Nodup
      ((SKSharp.Heat.Sites.historyTree SKSharp.EL.mLeft SKSharp.EL.mRight r.pivot []).windowForks
        Set.univ) := by
    show Multiset.Nodup
      ((combTree (Sum.inl SKSharp.EL.mLeft) (Sum.inl SKSharp.EL.mRight) r.pivot []).windowForks
        Set.univ)
    rw [comb_clocks]
    simp
  have hU := route_unique_clocks r.template.fresh r.valid hT
  exact unique_slot hU ((route_has_slot r.valid r.birth).mpr (Or.inl hv.mem))

private lemma assign_update (r : SKSharp.EL.MixRoute) (hb0 : r.birth ≠ 0) (hb1 : r.birth ≠ 1)
    (hbp : r.birth ≠ r.pivot) (σ : Paper.Overlap → Paper.Overlap) (p z : Paper.Overlap) :
    r.assign (Function.update σ r.birth z) p = Function.update (r.assign σ p) r.birth z := by
  funext x
  unfold SKSharp.EL.MixRoute.assign SKSharp.Heat.Placement.patchTimes
  by_cases hx : x = r.birth
  · subst hx
    simp [hb0, hb1, hbp]
  · simp [Function.update_of_ne hx]

private lemma tree_update (r : SKSharp.EL.MixRoute) (hb0 : r.birth ≠ 0) (hb1 : r.birth ≠ 1)
    (hbp : r.birth ≠ r.pivot) (σ : Paper.Overlap → Paper.Overlap) (p z : Paper.Overlap) :
    r.tree (Function.update σ r.birth z) p =
      r.path.tree.retimeClocks (Function.update (r.assign σ p) r.birth z) := by
  unfold SKSharp.EL.MixRoute.tree
  rw [assign_update r hb0 hb1 hbp]

private lemma scalar_eq (s : SKSharp.EL.Site) (r : SKSharp.EL.MixRoute) (hb0 : r.birth ≠ 0)
    (hb1 : r.birth ≠ 1) (hbp : r.birth ≠ r.pivot) (σ : Paper.Overlap → Paper.Overlap)
    (p z : Paper.Overlap) :
    r.scalar s σ p z = SKSharp.Heat.Sites.scalarFactor s.Q s.D.profile.val
      (SKSharp.Heat.Sites.pair SKSharp.EL.mLeft SKSharp.EL.mRight) {r.i, r.j}
      (r.path.tree.retimeClocks (Function.update (r.assign σ p) r.birth z)) := by
  unfold SKSharp.EL.MixRoute.scalar
  rw [tree_update r hb0 hb1 hbp]

private lemma scalar_vbound (β : ℝ) (hβ : 1 < β) (s : SKSharp.EL.Site) (hs : s.D.β = β)
    (r : SKSharp.EL.MixRoute) (hv : r.Valid) (σ : Paper.Overlap → Paper.Overlap)
    (p : Paper.Overlap) :
    SKSharp.EL.VBound (r.fiber σ p) (r.scalar s σ p)
      (max 1 (max 512 (SKSharp.Cavity.cumulantMoveCap 2 *
        SKSharp.Scalar.scalarMovingSlopeCap β 11 11))) := by
  set C : ℝ := SKSharp.Cavity.cumulantMoveCap 2 * SKSharp.Scalar.scalarMovingSlopeCap β 11 11
    with hCdef
  have hβ0 : 0 ≤ β := by linarith
  have hβQ : s.Q.beta = β := hs
  have hrate : s.Q.scalarRate ≤ β ^ 2 := by
    have h := SKSharp.Heat.Sites.scalarRate_le s.Q
    rw [hβQ] at h
    exact h
  have hsq : Real.sqrt s.Q.scalarRate ≤ β :=
    (Real.sqrt_le_sqrt hrate).trans_eq (Real.sqrt_sq hβ0)
  have hsqnn : 0 ≤ Real.sqrt s.Q.scalarRate := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C :=
    mul_nonneg (SKSharp.Cavity.cumulantMoveCap_nonneg 2)
      (SKSharp.Scalar.scalarMovingSlopeCap_nonneg β 11 11)
  have hCle : C ≤ max 1 (max 512 C) := le_max_of_le_right (le_max_of_le_right le_rfl)
  have hcard : ({r.i, r.j} : Finset ℕ).card = 2 := Finset.card_pair r.diff

  have hmarks : r.slots.length = 4 := by
    have h := congrArg List.length r.template.tags_eq
    rw [List.length_map, SKSharp.Cavity.tags_len (fun i => marks_length_two i), hcard] at h
    omega

  have hsize : r.path.tree.size ≤ 11 := by
    have h1 := (SKSharp.Heat.Placement.route_size r.valid).1
    simp only [SKSharp.Heat.Placement.comb_size, List.length_nil] at h1
    omega
  have hS : SKSharp.Scalar.scalarMovingSlopeCap (Real.sqrt s.Q.scalarRate)
      r.path.tree.size r.path.tree.size ≤ SKSharp.Scalar.scalarMovingSlopeCap β 11 11 :=
    (capBeta_mono hsqnn hsq _ _).trans (SKSharp.Scalar.scalarMovingSlopeCap_mono β hsize hsize)
  have hab : SKSharp.EL.mLeft ≠ SKSharp.EL.mRight := by
    simp [SKSharp.EL.mLeft, SKSharp.EL.mRight]
  obtain ⟨hb0, hb1, hbp⟩ := birth_avoids r hv
  have hU := unique_birth r hv
  have hL := hv.names

  have hsup : ∀ z ∈ r.fiber σ p, |r.scalar s σ p z| ≤ max 1 (max 512 C) := by
    intro z _
    have hb := SKSharp.Heat.Sites.abs_scalarFactor s.Q s.D.profile.val
      (SKSharp.Heat.Sites.pair SKSharp.EL.mLeft SKSharp.EL.mRight)
      (fun w => (SKSharp.Heat.Sites.pair_abs SKSharp.EL.mLeft SKSharp.EL.mRight w).le)
      {r.i, r.j} (r.tree (Function.update σ r.birth z) p)
    have hval : r.scalar s σ p z = SKSharp.Heat.Sites.scalarFactor s.Q s.D.profile.val
        (SKSharp.Heat.Sites.pair SKSharp.EL.mLeft SKSharp.EL.mRight) {r.i, r.j}
        (r.tree (Function.update σ r.birth z) p) := rfl
    rw [hval]
    refine hb.trans ?_
    unfold SKSharp.Heat.Sites.cumulantBound
    rw [hcard]
    have h512 : (2:ℝ) ^ ((2 + 1) ^ 2) = 512 := by norm_num
    rw [h512]
    exact le_max_of_le_right (le_max_left _ _)

  have hfg : ∀ x ∈ r.fiber σ p, ∀ y ∈ r.fiber σ p, x ≤ y →
      |r.scalar s σ p y - r.scalar s σ p x| ≤
        C * ((s.Q.levelClock y : ℝ) - (s.Q.levelClock x : ℝ)) := by
    intro x hx y hy hxy
    have hx' : r.cell (Function.update σ r.birth x) p := hx
    have hy' : r.cell (Function.update σ r.birth y) p := hy
    have hLip := SKSharp.Heat.Sites.scalarFactor_symbolicSlot_lipschitz s.Q s.D.profile.val
      SKSharp.EL.mLeft SKSharp.EL.mRight hab {r.i, r.j} r.path.tree (r.assign σ p) r.birth x y
      hU hL
      (by
        rw [← tree_update r hb0 hb1 hbp σ p x]
        exact SKSharp.Heat.Deletion.from_strict hx'.2.2)
      (by
        rw [← tree_update r hb0 hb1 hbp σ p y]
        exact SKSharp.Heat.Deletion.from_strict hy'.2.2)
    dsimp only at hLip
    have hφ : (s.Q.levelClock x : ℝ) ≤ (s.Q.levelClock y : ℝ) := s.Q.levelClock_mono hxy
    rw [scalar_eq s r hb0 hb1 hbp σ p y, scalar_eq s r hb0 hb1 hbp σ p x]
    refine hLip.trans ?_
    rw [hcard, abs_of_nonneg (sub_nonneg.mpr hφ)]
    calc SKSharp.Cavity.cumulantMoveCap 2 * (SKSharp.Scalar.scalarMovingSlopeCap
          (Real.sqrt s.Q.scalarRate) r.path.tree.size r.path.tree.size *
          ((s.Q.levelClock y : ℝ) - (s.Q.levelClock x : ℝ)))
        ≤ SKSharp.Cavity.cumulantMoveCap 2 * (SKSharp.Scalar.scalarMovingSlopeCap β 11 11 *
          ((s.Q.levelClock y : ℝ) - (s.Q.levelClock x : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hφ))
            (SKSharp.Cavity.cumulantMoveCap_nonneg 2)
      _ = C * ((s.Q.levelClock y : ℝ) - (s.Q.levelClock x : ℝ)) := by rw [hCdef]; ring
  unfold SKSharp.EL.VBound
  refine ⟨hsup, ?_⟩
  exact (eVar_le_of_lip (r.fiber σ p) (r.scalar s σ p) (fun q => (s.Q.levelClock q : ℝ)) C hC0
    (fun x _ => ⟨(s.Q.levelClock x).property.1, (s.Q.levelClock x).property.2⟩) hfg).trans
    (ENNReal.ofReal_le_ofReal hCle)

public theorem MixedScalar : SKSharp.EL.MixedScalarStatement := by
  intro β hβ
  refine ⟨max 1 (max 512 (SKSharp.Cavity.cumulantMoveCap 2 *
    SKSharp.Scalar.scalarMovingSlopeCap β 11 11)), le_max_left _ _, ?_⟩
  intro s hs r hv σ p
  exact scalar_vbound β hβ s hs r hv σ p

end SKSharp.EarlyLong.Proofs
