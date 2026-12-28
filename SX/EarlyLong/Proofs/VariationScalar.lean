module
public import SX.EarlyLong.Statements.Variation

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory
open scoped Classical ENNReal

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

private lemma assign_eq_update (r : SKSharp.EL.VRoute) (σ : Paper.Overlap → Paper.Overlap)
    (q : Paper.Overlap) :
    r.assignment σ q = Function.update (r.assignment σ 0) r.pivot q := by
  funext x
  unfold SKSharp.EL.VRoute.assignment SKSharp.Heat.Placement.patchTimes
  by_cases hx : x = r.pivot
  · subst hx
    simp
  · simp [Function.update_of_ne hx]

private lemma scalar_vbound (β : ℝ) (hβ : 1 < β) (s : SKSharp.EL.Site) (hs : s.D.β = β)
    (r : SKSharp.EL.VRoute) (hr : r.Ready) (σ : Paper.Overlap → Paper.Overlap) :
    SKSharp.EL.VBound (r.cell σ) (r.scalar s σ)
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

  have hmarks : r.marks.length = 4 := by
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
  have hab : SKSharp.EL.vLeft ≠ SKSharp.EL.vRight := by
    simp [SKSharp.EL.vLeft, SKSharp.EL.vRight]
  have hTree : ∀ q : Paper.Overlap,
      r.tree σ q = r.path.tree.retimeClocks (Function.update (r.assignment σ 0) r.pivot q) := by
    intro q
    unfold SKSharp.EL.VRoute.tree
    rw [assign_eq_update r σ q]
  have hs0 : ∀ x ∈ r.cell σ, SKSharp.Heat.Placement.StrictAt 0 (r.tree σ x) :=
    fun x hx => hx.2

  have hsup : ∀ q ∈ r.cell σ, |r.scalar s σ q| ≤ max 1 (max 512 C) := by
    intro q _
    have hb := SKSharp.Heat.Sites.abs_scalarFactor s.Q s.D.profile.val
      (SKSharp.Heat.Sites.pair SKSharp.EL.vLeft SKSharp.EL.vRight)
      (fun w => (SKSharp.Heat.Sites.pair_abs SKSharp.EL.vLeft SKSharp.EL.vRight w).le)
      {r.i, r.j} (r.tree σ q)
    have hval : r.scalar s σ q = SKSharp.Heat.Sites.scalarFactor s.Q s.D.profile.val
        (SKSharp.Heat.Sites.pair SKSharp.EL.vLeft SKSharp.EL.vRight) {r.i, r.j} (r.tree σ q) := rfl
    rw [hval]
    refine hb.trans ?_
    unfold SKSharp.Heat.Sites.cumulantBound
    rw [hcard]
    have h512 : (2:ℝ) ^ ((2 + 1) ^ 2) = 512 := by norm_num
    rw [h512]
    exact le_max_of_le_right (le_max_left _ _)

  have hfg : ∀ x ∈ r.cell σ, ∀ y ∈ r.cell σ, x ≤ y →
      |r.scalar s σ y - r.scalar s σ x| ≤ C * ((s.Q.levelClock y : ℝ) - (s.Q.levelClock x : ℝ)) := by
    intro x hx y hy hxy
    have hLip := SKSharp.Heat.Sites.scalarFactor_symbolicSlot_lipschitz s.Q s.D.profile.val
      SKSharp.EL.vLeft SKSharp.EL.vRight hab {r.i, r.j} r.path.tree (r.assignment σ 0) r.pivot x y
      hr.unique hr.labels
      (by rw [← hTree x]; exact SKSharp.Heat.Deletion.from_strict (hs0 x hx).2)
      (by rw [← hTree y]; exact SKSharp.Heat.Deletion.from_strict (hs0 y hy).2)
    dsimp only at hLip
    have eX : r.scalar s σ x = SKSharp.Heat.Sites.scalarFactor s.Q s.D.profile.val
        (SKSharp.Heat.Sites.pair SKSharp.EL.vLeft SKSharp.EL.vRight) {r.i, r.j}
        (r.path.tree.retimeClocks (Function.update (r.assignment σ 0) r.pivot x)) := by
      rw [← hTree x]; rfl
    have eY : r.scalar s σ y = SKSharp.Heat.Sites.scalarFactor s.Q s.D.profile.val
        (SKSharp.Heat.Sites.pair SKSharp.EL.vLeft SKSharp.EL.vRight) {r.i, r.j}
        (r.path.tree.retimeClocks (Function.update (r.assignment σ 0) r.pivot y)) := by
      rw [← hTree y]; rfl
    have hφ : (s.Q.levelClock x : ℝ) ≤ (s.Q.levelClock y : ℝ) := s.Q.levelClock_mono hxy
    rw [eY, eX]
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
  exact (eVar_le_of_lip (r.cell σ) (r.scalar s σ) (fun q => (s.Q.levelClock q : ℝ)) C hC0
    (fun x _ => ⟨(s.Q.levelClock x).property.1, (s.Q.levelClock x).property.2⟩) hfg).trans
    (ENNReal.ofReal_le_ofReal hCle)

public theorem VariationScalar : SKSharp.EL.VariationScalarStatement := by
  unfold SKSharp.EL.VariationScalarStatement
  intro β hβ
  refine ⟨max 1 (max 512 (SKSharp.Cavity.cumulantMoveCap 2 *
    SKSharp.Scalar.scalarMovingSlopeCap β 11 11)), le_max_left _ _, ?_⟩
  intro s hs r hr σ
  exact scalar_vbound β hβ s hs r hr σ

end SKSharp.EarlyLong.Proofs
