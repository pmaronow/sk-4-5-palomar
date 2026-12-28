module
public import Oscillation

@[expose] public section

open Set
open scoped Classical
namespace SKSharp.Packing
noncomputable section

def distance (l L y : ℝ) : ℝ := max 0 (max (l-y) (y-(l+L)))

def weight (l L r y : ℝ) : ℝ :=
  let u := 1+distance l L y/r
  1/(u*Real.sqrt u)

theorem distance_nonneg (l L y : ℝ) : 0 ≤ distance l L y := le_max_left _ _

theorem weight_pos {r : ℝ} (hr : 0 < r) (l L y : ℝ) : 0 < weight l L r y := by
  have h := div_nonneg (distance_nonneg l L y) hr.le
  unfold weight
  positivity

theorem weight_continuous (l L r : ℝ) (hr : 0 < r) : Continuous (weight l L r) := by
  let u (y : ℝ) := 1+distance l L y/r
  have hu : Continuous u := by
    unfold u distance
    fun_prop
  have hp (y : ℝ) : 0 < u y :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (distance_nonneg _ _ _) hr.le)
  exact continuous_const.div (hu.mul hu.sqrt) (fun y => (mul_pos (hp y)
    (Real.sqrt_pos.mpr (hp y))).ne')

private def kernel (k : ℕ) : ℝ := 1/(((k:ℝ)+1)*Real.sqrt ((k:ℝ)+1))

private def tail (k : ℕ) : ℝ := 1/Real.sqrt ((k:ℝ)+1)

private theorem kernel_nonneg (k : ℕ) : 0 ≤ kernel k := by unfold kernel; positivity

private theorem kernel_le_diff (k : ℕ) : kernel k ≤ 6*(tail k-tail (k+1)) := by
  let u : ℝ := k+1
  let a := Real.sqrt u
  let b := Real.sqrt (u+1)
  have hu : 1 ≤ u := by unfold u; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have ha : 0 < a := Real.sqrt_pos.mpr (zero_lt_one.trans_le hu)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have haa : a^2 = u := Real.sq_sqrt (by linarith)
  have hbb : b^2 = u+1 := Real.sq_sqrt (by linarith)
  have hb₂ : b ≤ 2*a := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [haa,hu]⟩
  have hc : b*(a+b) ≤ 6*u := by
    calc
      _ ≤ (2*a)*(3*a) := mul_le_mul hb₂ (by linarith) (by positivity) (by positivity)
      _ = 6*u := by nlinarith only [haa]
  have heq : 1/a-1/b = 1/(a*b*(a+b)) := by
    have hab : 0 < a+b := by positivity
    field_simp
    nlinarith only [haa,hbb]
  have hs : ((k+1:ℕ):ℝ)+1 = u+1 := by push_cast; rfl
  unfold kernel tail
  rw [hs]
  change 1/(u*a) ≤ 6*(1/a-1/b)
  rw [heq,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hd := mul_le_mul_of_nonneg_left hc ha.le
  linarith only [hd]

private theorem sum_kernel_aux (n : ℕ) :
    (∑ k ∈ Finset.range n, kernel k) ≤ 6*(1-tail n) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,kernel_le_diff n]

private theorem sum_kernel (n : ℕ) : (∑ k ∈ Finset.range n, kernel k) ≤ 6 := by
  have ht : 0 ≤ tail n := by unfold tail; positivity
  linarith only [sum_kernel_aux n,ht]

private theorem weight_le_kernel {l L r y : ℝ} {k : ℕ}
    (hr : 0 < r) (hk : (k:ℝ)*r ≤ distance l L y) : weight l L r y ≤ kernel k := by
  have h : (k:ℝ)+1 ≤ 1+distance l L y/r := by
    linarith only [(le_div_iff₀ hr).mpr hk]
  unfold weight kernel
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private theorem tileDifference {β L : ℝ} (J : Core β) {i j : Fin (countTiles J L)}
    (hij : i ≤ j) : tileLeft J L j - tileLeft J L i = (3*((j.val-i.val : ℕ):ℝ))*L := by
  have h : i.val ≤ j.val := hij
  rw [Nat.cast_sub h]
  unfold tileLeft
  ring

private theorem kernel_zero : kernel 0 = 1 := by norm_num [kernel]

private theorem sum_shifted_kernel (n : ℕ) :
    (∑ k ∈ Finset.range n, kernel (k-1)) ≤ 7 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_one, zero_tsub, kernel_zero]
    linarith only [sum_kernel n]

private theorem leftSum {β L r : ℝ} (J : Core β) (hr : 0 < r) (hL : r ≤ L)
    (y q w : ℝ) (hw : w ≤ 3*L) :
    (∑ i ∈ (Finset.univ : Finset (Fin (countTiles J L))).filter
      (fun i => tileLeft J L i+q ≤ y), weight (tileLeft J L i+q) w r y) ≤ 7 := by
  let s := (Finset.univ : Finset (Fin (countTiles J L))).filter (fun i => tileLeft J L i+q ≤ y)
  change (∑ i ∈ s, weight (tileLeft J L i+q) w r y) ≤ 7
  have hL' := hr.trans_le hL
  by_cases hs : s.Nonempty
  · let j := s.max' hs
    have hj := s.max'_mem hs
    have hy : tileLeft J L j+q ≤ y := (Finset.mem_filter.mp hj).2
    have hmax {i : Fin (countTiles J L)} (hi : i ∈ s) : i.val ≤ j.val := s.le_max' i hi
    refine (Finset.sum_le_sum_of_injOn (t := Finset.range (countTiles J L))
      (g := fun k => kernel (k-1)) (fun i => j.val-i.val) ?_ ?_ ?_
      (fun k _ _ => kernel_nonneg (k-1))).trans (sum_shifted_kernel _)
    · intro i hi i' hi' he
      have h₁ := hmax hi
      have h₂ := hmax hi'
      change j.val-i.val = j.val-i'.val at he
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      have hj' := j.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      let k := j.val-i.val
      apply weight_le_kernel hr
      change ((k-1:ℕ):ℝ)*r ≤ distance (tileLeft J L i+q) w y
      by_cases hz : k = 0
      · simpa [hz] using distance_nonneg (tileLeft J L i+q) w y
      have hkn : 1 ≤ k := by omega
      have hk : (1:ℝ) ≤ k := by exact_mod_cast hkn
      have hdiff : tileLeft J L j - tileLeft J L i = (3*(k:ℝ))*L :=
        tileDifference J (hmax hi)
      calc
        _ ≤ ((k-1:ℕ):ℝ)*L := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = ((k:ℝ)-1)*L := by rw [Nat.cast_sub hkn, Nat.cast_one]
        _ ≤ y-(tileLeft J L i+q+w) := by
          nlinarith only [hdiff,hy,hw,mul_nonneg (sub_nonneg.mpr hk) hL'.le]
        _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    norm_num

private theorem rightSum {β L r : ℝ} (J : Core β) (hr : 0 < r) (hL : r ≤ L)
    (y q w : ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin (countTiles J L))).filter
      (fun i => ¬tileLeft J L i+q ≤ y), weight (tileLeft J L i+q) w r y) ≤ 6 := by
  let s := (Finset.univ : Finset (Fin (countTiles J L))).filter (fun i => ¬tileLeft J L i+q ≤ y)
  change (∑ i ∈ s, weight (tileLeft J L i+q) w r y) ≤ 6
  have hL' := hr.trans_le hL
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hj := s.min'_mem hs
    have hy : y ≤ tileLeft J L j+q := (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
    have hmin {i : Fin (countTiles J L)} (hi : i ∈ s) : j.val ≤ i.val := s.min'_le i hi
    refine (Finset.sum_le_sum_of_injOn (t := Finset.range (countTiles J L))
      (g := kernel) (fun i => i.val-j.val) ?_ ?_ ?_ (fun k _ _ => kernel_nonneg k)).trans
      (sum_kernel _)
    · intro i hi i' hi' he
      have h₁ := hmin hi
      have h₂ := hmin hi'
      change i.val-j.val = i'.val-j.val at he
      exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      have hi' := i.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      let k := i.val-j.val
      apply weight_le_kernel hr
      change (k:ℝ)*r ≤ distance (tileLeft J L i+q) w y
      have hdiff : tileLeft J L i - tileLeft J L j = (3*(k:ℝ))*L :=
        tileDifference J (hmin hi)
      calc
        _ ≤ (k:ℝ)*L := mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ tileLeft J L i+q-y := by
          nlinarith only [hdiff,hy,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hL'.le]
        _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    norm_num

private theorem sum_weight_shifted {β L r : ℝ} (J : Core β) (hr : 0 < r) (hL : r ≤ L)
    (y q w : ℝ) (hw : w ≤ 3*L) : (∑ i, weight (tileLeft J L i+q) w r y) ≤ 13 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => tileLeft J L i+q ≤ y)]
  linarith only [add_le_add (leftSum J hr hL y q w hw) (rightSum J hr hL y q w)]

theorem sum_weight_le {β L r : ℝ} (J : Core β) (hr : 0 < r) (hL : r ≤ L) (y : ℝ) :
    (∑ i, weight (tileLeft J L i) L r y) ≤ 13 := by
  simpa only [add_zero] using sum_weight_shifted J hr hL y 0 L (by linarith)

theorem sum_padded_weight_le {β L r : ℝ} (J : Core β) (hr : 0 < r) (hL : r ≤ L) (y : ℝ) :
    (∑ i, weight (tileLeft J L i-L) (3*L) r y) ≤ 13 := by
  simpa only [sub_eq_add_neg] using sum_weight_shifted J hr hL y (-L) (3*L) le_rfl

end
end SKSharp.Packing
