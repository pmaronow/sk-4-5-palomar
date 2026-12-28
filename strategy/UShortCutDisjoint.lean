module
public import UShortCutBlocks

@[expose] public section

open Set

namespace SKSharp.UpperFlank
noncomputable section

theorem cutLevelRect_inside {R : ℝ} (hR : 0 < R) {n i k : ℕ} (hk : k < 2^n) :
    cutLevelRect R n i k ⊆ Ico ((i:ℝ)*R) (((i:ℝ)+2)*R) := by
  have hL : 0 < 2*R := by positivity
  have hM := cutMesh_pos hL n
  have hN := cutMesh_pos hL (n+1)
  have hp := cutMesh_succ (2*R) n
  have hk' : (k:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hBound := mul_le_mul_of_nonneg_right hk' hM.le
  have he : (2:ℝ)^n*cutMesh (2*R) n = 2*R := by unfold cutMesh; field_simp
  rw [he] at hBound
  intro y hy
  change (i:ℝ)*R+(k:ℝ)*cutMesh (2*R) n ≤ y ∧
    y < (i:ℝ)*R+(k:ℝ)*cutMesh (2*R) n+cutMesh (2*R) (n+1) at hy
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hM.le)).trans hy.1,
    by linarith only [hy.2,hBound,hp,hN]⟩

private theorem rect_gap {R : ℝ} (hR : 0 < R) {n i j k k' : ℕ} (hk : k < 2^n) (hk' : k' < 2^n)
    (hGap : i+2 ≤ j) : Disjoint (cutLevelRect R n i k) (cutLevelRect R n j k') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hGap : (i:ℝ)+2 ≤ j) hR.le
  exact (not_lt_of_ge (h.trans (cutLevelRect_inside hR hk' hy').1)) (cutLevelRect_inside hR hk hy).2

private theorem half_gap {R : ℝ} (hR : 0 < R) {n i k k' : ℕ} (hGap : k < k') :
    Disjoint (cutLevelRect R n i k) (cutLevelRect R n i k') := by
  let L := 2*R
  have hL : 0 < L := by unfold L; positivity
  have hMesh := cutMesh_pos hL n
  have hSmall := cutMesh_pos hL (n+1)
  have hEq := cutMesh_succ L n
  rw [Set.disjoint_left]
  intro y hy hy'
  change (i:ℝ)*R+(k:ℝ)*cutMesh L n ≤ y ∧ y < (i:ℝ)*R+(k:ℝ)*cutMesh L n+cutMesh L (n+1) at hy
  change (i:ℝ)*R+(k':ℝ)*cutMesh L n ≤ y ∧ y < (i:ℝ)*R+(k':ℝ)*cutMesh L n+cutMesh L (n+1) at hy'
  have hN : (k:ℝ)+1 ≤ k' := by exact_mod_cast (Nat.succ_le_of_lt hGap)
  have hM := mul_le_mul_of_nonneg_right hN hMesh.le
  linarith only [hy.2,hy'.1,hM,hSmall,hEq]

theorem cutLevelRect_disjoint_same_parity {R : ℝ} (hR : 0 < R) {n i j k k' : ℕ}
    (hk : k < 2^n) (hk' : k' < 2^n) (hParity : i%2 = j%2) (hNe : (i,k) ≠ (j,k')) :
    Disjoint (cutLevelRect R n i k) (cutLevelRect R n j k') := by
  rcases lt_trichotomy i j with hij|hij|hji
  · exact rect_gap hR hk hk' (by omega)
  · subst j
    have hkk' : k ≠ k' := fun h => hNe (congrArg (fun k => (i,k)) h)
    exact (lt_or_gt_of_ne hkk').elim (half_gap hR) (fun h => (half_gap hR h).symm)
  · exact (rect_gap hR hk' hk (by omega)).symm

theorem cut_depth_disjoint {a L x y : ℝ} (hL : 0 < L) {n m : ℕ} (h : n < m)
    (hn : y ∈ Ico (cutPoint a L n x) (cutPoint a L (n+1) x))
    (hm : y ∈ Ico (cutPoint a L m x) (cutPoint a L (m+1) x)) : False :=
  (not_lt_of_ge ((cutPoint_mono hL h).trans hm.1)) hn.2

theorem cut_last_disjoint {a L x y : ℝ} (hL : 0 < L) {n J : ℕ} (h : n < J)
    (hn : y ∈ Ico (cutPoint a L n x) (cutPoint a L (n+1) x))
    (hJ : y ∈ Ico (cutPoint a L J x) x) : False :=
  (not_lt_of_ge ((cutPoint_mono hL h).trans hJ.1)) hn.2

end
end SKSharp.UpperFlank
