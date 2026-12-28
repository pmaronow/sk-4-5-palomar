module
public import UPairBins

@[expose] public section

open Set

namespace SKSharp.UpperFlank
noncomputable section

def cutMesh (L : ℝ) (n : ℕ) : ℝ := L/(2:ℝ)^n

def cutIndex (a L : ℝ) (n : ℕ) (x : ℝ) : ℕ := cellIndex (cutMesh L n) (x-a)

def cutPoint (a L : ℝ) (n : ℕ) (x : ℝ) : ℝ := a+(cutIndex a L n x:ℝ)*cutMesh L n

def cutHalf (a L : ℝ) (n k : ℕ) : Set ℝ :=
  Ico (a+(k:ℝ)*cutMesh L n) (a+(k:ℝ)*cutMesh L n+cutMesh L (n+1))

theorem cutMesh_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < cutMesh L n := by unfold cutMesh; positivity

theorem cutMesh_succ (L : ℝ) (n : ℕ) : 2*cutMesh L (n+1) = cutMesh L n := by
  unfold cutMesh
  rw [pow_succ]
  ring

theorem cutIndex_parent (a L x : ℝ) (n : ℕ) :
    cutIndex a L (n+1) x / 2 = cutIndex a L n x := by
  unfold cutIndex cellIndex
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [div_div,show ((2:ℕ):ℝ) = 2 by norm_num,mul_comm,cutMesh_succ]

theorem cutPoint_mem {a L x : ℝ} (hL : 0 < L) (hx : a ≤ x) (n : ℕ) :
    x ∈ Ico (cutPoint a L n x) (cutPoint a L n x+cutMesh L n) := by
  have h := mem_cellIndex_bin (cutMesh_pos hL n) (sub_nonneg.mpr hx)
  change (cutIndex a L n x:ℝ)*cutMesh L n ≤ x-a ∧
    x-a < ((cutIndex a L n x:ℝ)+1)*cutMesh L n at h
  unfold cutPoint
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem cutIndex_lt {a L x : ℝ} (hL : 0 < L) (hx : x ∈ Ico a (a+L)) (n : ℕ) :
    cutIndex a L n x < 2^n := by
  apply (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx.1) (cutMesh_pos hL n).le)).2
  · have h := cutMesh_pos hL n
    change (x-a)/cutMesh L n < ((2^n:ℕ):ℝ)
    apply (div_lt_iff₀ h).mpr
    have he : ((2^n:ℕ):ℝ)*cutMesh L n = L := by
      unfold cutMesh
      push_cast
      field_simp
    rw [he]
    linarith only [hx.2]

theorem cutPoint_zero {a L x : ℝ} (hL : 0 < L) (hx : x ∈ Ico a (a+L)) : cutPoint a L 0 x = a := by
  have h := cutIndex_lt hL hx 0
  have he : cutIndex a L 0 x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  simp [cutPoint,he]

theorem cutPoint_succ (a L x : ℝ) (n : ℕ) :
    cutPoint a L (n+1) x = cutPoint a L n x+((cutIndex a L (n+1) x%2:ℕ):ℝ)*cutMesh L (n+1) := by
  have h := (Nat.mod_add_div (cutIndex a L (n+1) x) 2).symm
  rw [cutIndex_parent a L x n] at h
  have he : (cutIndex a L (n+1) x:ℝ) = (cutIndex a L (n+1) x%2:ℕ)+2*(cutIndex a L n x:ℝ) := by exact_mod_cast h
  unfold cutPoint
  rw [he,← cutMesh_succ L n]
  ring

theorem cutPoint_mono {a L x : ℝ} (hL : 0 < L) : Monotone (fun n => cutPoint a L n x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cutPoint_succ a L x n]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (cutMesh_pos hL _).le)

theorem cutHalf_membership (a L x y : ℝ) (n : ℕ) :
    y ∈ Ico (cutPoint a L n x) (cutPoint a L (n+1) x) ↔
      ∃ k : ℕ, cutIndex a L (n+1) x = 2*k+1 ∧ y ∈ cutHalf a L n k := by
  let b := cutIndex a L (n+1) x
  have h := b.mod_add_div 2
  have hm : b%2 < 2 := Nat.mod_lt b (by norm_num)
  constructor
  · intro hy
    have hb : b%2 = 1 := by
      by_contra hne
      have hzero : b%2 = 0 := by omega
      have he := cutPoint_succ a L x n
      change cutPoint a L (n+1) x = cutPoint a L n x+(b%2:ℕ)*cutMesh L (n+1) at he
      rw [hzero,Nat.cast_zero,zero_mul,add_zero] at he
      exact (not_lt_of_ge hy.1) (he ▸ hy.2)
    have hk : b = 2*(cutIndex a L n x)+1 := by
      have hParent : b/2 = cutIndex a L n x := cutIndex_parent a L x n
      omega
    refine ⟨cutIndex a L n x,hk,⟨hy.1,?_⟩⟩
    have he := cutPoint_succ a L x n
    change cutPoint a L (n+1) x = cutPoint a L n x+(b%2:ℕ)*cutMesh L (n+1) at he
    rw [hb,Nat.cast_one,one_mul] at he
    exact he ▸ hy.2
  · rintro ⟨k,hk,hy⟩
    have hParent := cutIndex_parent a L x n
    have hIdx : cutIndex a L n x = k := by omega
    have hb : cutIndex a L (n+1) x%2 = 1 := by omega
    have hLo : cutPoint a L n x = a+(k:ℝ)*cutMesh L n := by rw [cutPoint,hIdx]
    have hHi : cutPoint a L (n+1) x = a+(k:ℝ)*cutMesh L n+cutMesh L (n+1) := by
      rw [cutPoint_succ a L x n,hb,Nat.cast_one,one_mul,hLo]
    rwa [hLo,hHi]

theorem cut_staircase {a L x y : ℝ} (hL : 0 < L) (hx : x ∈ Ico a (a+L)) (J : ℕ) :
    y ∈ Ico a x ↔ (∃ n < J, ∃ k < 2^n, cutIndex a L (n+1) x = 2*k+1 ∧ y ∈ cutHalf a L n k) ∨
      y ∈ Ico (cutPoint a L J x) x := by
  have hBase := cutPoint_zero hL hx
  have hMono : Monotone (fun n => cutPoint a L n x) := cutPoint_mono hL
  have hStart (n : ℕ) : a ≤ cutPoint a L n x := by
    have h := hMono (Nat.zero_le n)
    change cutPoint a L 0 x ≤ cutPoint a L n x at h
    rwa [hBase] at h
  have hSplit : y ∈ Ico a x ↔ y ∈ Ico a (cutPoint a L J x) ∨ y ∈ Ico (cutPoint a L J x) x := by
    rw [← mem_union,Ico_union_Ico_eq_Ico (hStart J) (cutPoint_mem hL hx.1 J).1]
  rw [hSplit]
  refine or_congr ?_ Iff.rfl
  clear hSplit
  induction J with
  | zero => simp [hBase]
  | succ J ih =>
    have h := hMono (Nat.le_succ J)
    rw [← Ico_union_Ico_eq_Ico (hStart J) h,mem_union,ih,cutHalf_membership a L x y]
    constructor
    · rintro (⟨n,hn,k,hk,hf,hy⟩|⟨k,hk,hy⟩)
      · exact ⟨n,Nat.lt_succ_of_lt hn,k,hk,hf,hy⟩
      · have hPar := cutIndex_parent a L x J
        have hIdx := cutIndex_lt hL hx J
        exact ⟨J,Nat.lt_succ_self J,k,(show k < 2^J by omega),hk,hy⟩
    · rintro ⟨n,hn,k,hk,hf,hy⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp hn) with hn' | rfl
      · exact Or.inl ⟨n,hn',k,hk,hf,hy⟩
      · exact Or.inr ⟨k,hf,hy⟩

end
end SKSharp.UpperFlank
