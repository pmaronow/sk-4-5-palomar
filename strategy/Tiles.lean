module
public import Smoothing
public import Price
public import Ranks

@[expose] public section

open MeasureTheory Set SKSharp.Scalar
namespace SKSharp
noncomputable section

variable {β L δ M : ℝ} {J : Core β} {n : ℕ} {l : Fin n → ℝ}

def countTiles (J : Core β) (L : ℝ) := ⌊(J.c-J.a)/(3*L)⌋₊

def tileLeft (J : Core β) (L : ℝ) (i : Fin (countTiles J L)) := J.a + (3*i.val+1)*L

structure Tiling (J : Core β) (l : Fin n → ℝ) (L : ℝ) : Prop where
  length : 0 < L
  cover : (J.c-J.a)/6 ≤ n*L
  total : n*L ≤ 1
  inside : ∀ i, Icc (l i-L) (l i+2*L) ⊆ Icc J.a J.c
  ordered : ∀ i j, i < j → l i+2*L ≤ l j-L

theorem tiles (J : Core β) (hL : 0 < L) (hs : 6*L ≤ J.c-J.a) :
    Tiling J (tileLeft J L) L := by
  let n := countTiles J L
  have hw := sub_pos.mpr J.width
  have h3 : 0 < 3*L := by positivity
  have hn : (n:ℝ)*(3*L) ≤ J.c-J.a :=
    (le_div_iff₀ h3).mp (Nat.floor_le (by positivity))
  have hu : J.c-J.a < ((n:ℝ)+1)*(3*L) := (div_lt_iff₀ h3).mp (Nat.lt_floor_add_one _)
  refine ⟨hL,?_,?_,?_,?_⟩
  · change _ ≤ (n:ℝ)*L
    linarith
  · change (n:ℝ)*L ≤ _
    linarith [J.start,J.interior,J.top.2]
  · intro i
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n from i.isLt)
    unfold tileLeft
    exact Icc_subset_Icc
      (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hL.le])
      (by linarith only [hn,mul_le_mul_of_nonneg_right hi hL.le])
  · intro i j h
    have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold tileLeft
    linarith only [mul_le_mul_of_nonneg_right hi hL.le]

def taps (l : Fin n → ℝ) (L δ : ℝ) (s : Fin n → Bool) (u : ℝ) :=
  ∑ i, pulse (l i) L δ (signVal (s i)) u

theorem tapsCont (l : Fin n → ℝ) (L δ : ℝ) (s : Fin n → Bool) :
    Continuous (taps l L δ s) :=
  continuous_finsetSum _ (fun _ _ => pulseCont _ _ _ _)

theorem tapsZero (hL : 0 < L) (s : Fin n → Bool) {u : ℝ}
    (h : ∀ i, u ∉ Ioo (l i) (l i+L)) : taps l L δ s u = 0 :=
  Finset.sum_eq_zero fun i _ => pulseZero hL (h i)

theorem pulseLip (hL : 0 < L) (hδ : 0 < δ) (hm : ShapeBound M)
    (v : Bool) {t x : ℝ} (hx : x ∈ Icc t (t+L)) (y : ℝ) :
    |pulse t L δ (signVal v) y - pulse t L δ (signVal v) x| ≤ M*δ*|y-x| := by
  have hu : (x-t)/L ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hL.le,
    (div_le_one hL).mpr (by linarith [hx.2])⟩
  have he : cutShape ((x-t)/L) = shape ((x-t)/L) := by
    rw [cutShape,min_eq_right hu.2,max_eq_right hu.1]
  unfold pulse
  rw [he,← mul_sub,abs_mul,abs_mul,abs_mul,absSign,abs_of_pos hδ,abs_of_pos hL]
  refine (mul_le_mul_of_nonneg_left (hm.lip _ hu ((y-t)/L)) (by positivity)).trans_eq ?_
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hL]
  field_simp

namespace Tiling

variable (t : Tiling J l L)

include t in
theorem separate : Pairwise fun i j =>
    Disjoint (Ioc (l i-L) (l i+2*L)) (Ioc (l j-L) (l j+2*L)) := by
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact Ioc_disjoint_Ioc_of_le (t.ordered i j h)
  · exact (Ioc_disjoint_Ioc_of_le (t.ordered j i h)).symm

include t in
theorem inner (i : Fin n) : Icc (l i) (l i+L) ⊆ Icc J.a J.c :=
  (bandSubset (l i) t.length).trans (t.inside i)

include t in
theorem one (s : Fin n → Bool) (i : Fin n) {u : ℝ} (hu : u ∈ Icc (l i-L) (l i+2*L)) :
    taps l L δ s u = pulse (l i) L δ (signVal (s i)) u := by
  unfold taps
  apply Finset.sum_eq_single i
  · intro j _ h
    apply pulseZero t.length
    intro hj
    rcases lt_or_gt_of_ne h with hj'|hj'
    · linarith [t.length,t.ordered j i hj',hu.1,hj.2]
    · linarith [t.length,t.ordered i j hj',hu.2,hj.1]
  · simp

include t in
theorem off (s : Fin n → Bool) {x : ℝ} (hx : x ∉ Ioo J.a J.c) : taps l L δ s x = 0 := by
  apply tapsZero t.length
  intro i hi
  apply hx
  have h' := t.inside i (left_mem_Icc.mpr (by linarith [t.length]))
  have h'' := t.inside i (right_mem_Icc.mpr (by linarith [t.length]))
  exact ⟨by linarith [t.length,hi.1,h'.1],by linarith [t.length,hi.2,h''.2]⟩

include t in
theorem lip (hδ : 0 < δ) (hm : ShapeBound M) (s : Fin n → Bool) (x y : ℝ) :
    |taps l L δ s y - taps l L δ s x| ≤ 2*M*δ*|y-x| := by
  have hM := hm.pos
  have hu (i) {z} (h : z ∈ Ioo (l i) (l i+L)) :=
    t.one (δ := δ) s i (bandSubset _ t.length (Ioo_subset_Icc_self h))
  by_cases same : ∃ i, x ∈ Ioo (l i) (l i+L) ∧ y ∈ Ioo (l i) (l i+L)
  · obtain ⟨i,hx,hy⟩ := same
    rw [hu i hy,hu i hx]
    refine (pulseLip t.length hδ hm _ (Ioo_subset_Icc_self hx) y).trans ?_
    linarith only [show 0 ≤ M*δ*|y-x| by positivity]
  have h (u v : ℝ) (hn : ∀ i, u ∈ Ioo (l i) (l i+L) → v ∉ Ioo (l i) (l i+L)) :
      |taps l L δ s u| ≤ M*δ*|v-u| := by
    by_cases ex : ∃ i, u ∈ Ioo (l i) (l i+L)
    · obtain ⟨i,hi⟩ := ex
      have he := pulseLip t.length hδ hm (s i) (Ioo_subset_Icc_self hi) v
      rw [pulseZero t.length (hn i hi),zero_sub,abs_neg] at he
      rwa [hu i hi]
    push Not at ex
    rw [tapsZero t.length s ex,abs_zero]
    positivity
  have h1 := h x y fun i hx hy => same ⟨i,hx,hy⟩
  have h2 := h y x fun i hy hx => same ⟨i,hx,hy⟩
  rw [abs_sub_comm x y] at h2
  exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (by ring))

end Tiling

theorem Tiling.increments (t : Tiling J l L) (hδ : 0 < δ) (hm : ShapeBound M)
    (hs : 10*M*δ ≤ J.k) (v : Fin n → Bool) {f : ℝ → ℝ} (hf : Monotone f)
    (he : ∀ x ∈ Icc J.a J.c, f x = equilibrium β x) (x y : ℝ) (hxy : x ≤ y) :
    let d := (f y+taps l L δ v y)-(f x+taps l L δ v x)
    4*(f y-f x) ≤ 5*d ∧ 5*d ≤ 6*(f y-f x) := by
  suffices h : 5*|taps l L δ v y-taps l L δ v x| ≤ f y-f x by
    dsimp only
    constructor <;> linarith only [h,le_abs_self (taps l L δ v y-taps l L δ v x),
      neg_le_abs (taps l L δ v y-taps l L δ v x)]
  have h := hf hxy
  by_cases lo : y ≤ J.a
  · rw [t.off v (fun h => lo.not_gt h.1),t.off v (fun h => (hxy.trans lo).not_gt h.1),
      sub_zero,abs_zero]
    linarith
  by_cases hi : J.c ≤ x
  · rw [t.off v (fun h => (hi.trans hxy).not_gt h.2),t.off v (fun h => hi.not_gt h.2),
      sub_zero,abs_zero]
    linarith
  have hx : max J.a x ∈ Icc J.a J.c :=
    ⟨le_max_left _ _,max_le J.width.le (le_of_not_ge hi)⟩
  have hy : min J.c y ∈ Icc J.a J.c :=
    ⟨le_min J.width.le (le_of_not_ge lo),min_le_left _ _⟩
  have hxy' : max J.a x ≤ min J.c y := max_le hy.1 (le_min (le_of_not_ge hi) hxy)
  have he₁ : taps l L δ v x = taps l L δ v (max J.a x) := by
    rcases le_total J.a x with hu|hu
    · rw [max_eq_right hu]
    rw [max_eq_left hu,t.off v (fun h => hu.not_gt h.1),t.off v (fun h => lt_irrefl _ h.1)]
  have he₂ : taps l L δ v y = taps l L δ v (min J.c y) := by
    rcases le_total y J.c with hu|hu
    · rw [min_eq_right hu]
    rw [min_eq_left hu,t.off v (fun h => hu.not_gt h.2),t.off v (fun h => lt_irrefl _ h.2)]
  rw [he₁,he₂]
  apply le_trans _ (sub_le_sub (hf (min_le_right J.c y)) (hf (le_max_right J.a x)))
  rw [he _ hy,he _ hx]
  have hl := t.lip hδ hm v (max J.a x) (min J.c y)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy')] at hl
  exact le_trans (by linarith only [hl,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy')])
    (J.lower _ hx _ hy hxy')

theorem Tiling.onCell {B : ℝ} (t : Tiling J l L) (hδ : L ≤ δ) (hm : ShapeBound M)
    (hB : 2*J.H+M ≤ B) (v : Fin n → Bool) (μ : Paper.ParisiMeasure)
    (he : ∀ x ∈ Icc J.a J.c, Paper.parisiCDF μ x = equilibrium β x + taps l L δ v x)
    (i : Fin n) : OnCell μ (l i) L B δ := by
  have hL := t.length
  have hd := hL.trans_le hδ
  have hM := hm.pos
  have hH := J.bound
  have hu := (t.inner i).trans J.inside
  have hl := left_mem_Icc.mpr (show l i ≤ l i+L by linarith)
  have hr := right_mem_Icc.mpr (show l i ≤ l i+L by linarith)
  have he' (u : ℝ) (h : u ∈ Icc (l i) (l i+L)) :
      Paper.parisiCDF μ u = equilibrium β u + pulse (l i) L δ (signVal (v i)) u := by
    rw [he _ (t.inner i h),t.one v i (bandSubset _ hL h)]
  refine ⟨hu,?_,?_,equilibrium β (l i),density β J.q (l i),?_⟩
  · intro u h
    have hm₁ := t.inside i (left_mem_Icc.mpr (by linarith [hL]))
    have hm₂ := t.inside i (right_mem_Icc.mpr (by linarith [hL]))
    have hn := Icc_mem_nhds (show J.a < u by linarith [hm₁.1,h.1])
      (show u < J.c by linarith [hm₂.2,h.2])
    have hu' : LipschitzOnWith (Real.toNNReal J.H) (equilibrium β) (Icc J.a J.c) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hH.le]
      exact J.lip y hy x hx
    refine ((hu'.continuousOn.continuousAt hn).add (tapsCont l L δ v).continuousAt).congr ?_
    filter_upwards [hn] with z hz
    exact (he z hz).symm
  · rw [he' _ hr,he' _ hl,pulseZero hL (show l i+L ∉ Ioo (l i) (l i+L) by simp),
      pulseZero hL (show l i ∉ Ioo (l i) (l i+L) by simp),add_zero,add_zero]
    have hx := J.lip _ (t.inner i hl) _ (t.inner i hr)
    rw [add_sub_cancel_left,abs_of_pos hL] at hx
    exact (le_abs_self _).trans (hx.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hB,hM,hH]) hL.le))
  · intro u h
    have hw := J.taylor _ (t.inner i hl) _ (t.inner i h) h.1
    have hp : |pulse (l i) L δ (signVal (v i)) u| ≤ M*δ*L := by
      have hx : (u-l i)/L ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr h.1) hL.le,
        (div_le_one hL).mpr (by linarith [h.2])⟩
      unfold pulse cutShape
      rw [min_eq_right hx.2,max_eq_right hx.1,abs_mul,abs_mul,abs_mul,absSign,
        abs_of_pos hd,abs_of_pos hL]
      exact (mul_le_mul_of_nonneg_left (hm.size _ hx) (by positivity)).trans_eq (by ring)
    have hw' : (u-l i)^2 ≤ δ*L := by
      rw [sq]
      exact mul_le_mul (by linarith [h.2]) (by linarith [h.2]) (sub_nonneg.mpr h.1) hd.le
    rw [he' _ h,add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add (hw.trans
      (mul_le_mul_of_nonneg_left hw' hH.le)) hp).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right
      (show J.H+M ≤ B by linarith only [hB,hH]) (by positivity : 0 ≤ δ*L)]
end
end SKSharp
