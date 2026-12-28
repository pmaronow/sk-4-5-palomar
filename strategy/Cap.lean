module
public import SKUpper.Definitions.Local.I.FixedCenter
public import Mathlib

@[expose] public section

open MeasureTheory SKUpper Set

namespace SKSharp.Cap
noncomputable section

variable {H u τ ε x y s : ℝ} {Q : ℝ → ℝ}

def index (H x : ℝ) := ⌊x/H⌋₊
def start (H x : ℝ) := (index H x : ℝ) * H
def stop (H x : ℝ) := start H x + H
def rate (H u τ x : ℝ) := τ / Real.sqrt (u + stop H x)
def line (Q : ℝ → ℝ) (H u τ x : ℝ) := Q x + rate H u τ x * (x-start H x)
def capped (Q : ℝ → ℝ) (H u τ x : ℝ) := min (line Q H u τ x) (Q (stop H x))
def center (Q : ℝ → ℝ) (H u τ ε x : ℝ) := (1-ε)*capped Q H u τ x + ε*x

theorem bounds (hH : 0 < H) (hx : 0 ≤ x) : start H x ≤ x ∧ x < stop H x := by
  refine ⟨(le_div_iff₀ hH).mp (Nat.floor_le (by positivity)),?_⟩
  convert! (div_lt_iff₀ hH).mp (Nat.lt_floor_add_one (x/H)) using 1
  unfold stop start index
  ring

theorem advance (hH : 0 < H) (hi : index H x < index H y) : stop H x ≤ start H y := by
  have hu : (index H x : ℝ)+1 ≤ index H y := by
    exact_mod_cast (show index H x+1 ≤ index H y from hi)
  exact (le_of_eq (by unfold start; ring : start H x+H = (index H x:ℝ)*H+1*H)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hu hH.le)

theorem above (hQ : Monotone Q) (hH : 0 < H) (ht : 0 ≤ τ) (hx : 0 ≤ x) :
    Q x ≤ capped Q H u τ x := by
  have h := bounds hH hx
  exact le_min (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg ht (Real.sqrt_nonneg _)) (sub_nonneg.mpr h.1))) (hQ h.2.le)

theorem lineSlope (hQ : Monotone Q) (hxy : x ≤ y) (he : index H x = index H y) :
    rate H u τ x * (y-x) ≤ line Q H u τ y - line Q H u τ x := by
  unfold line rate stop start
  rw [he]
  linarith only [hQ hxy]

theorem ordered (hQ : Monotone Q) (hH : 0 < H) (ht : 0 ≤ τ)
    (hx : 0 ≤ x) (hxy : x ≤ y) : capped Q H u τ x ≤ capped Q H u τ y := by
  have hi : index H x ≤ index H y := Nat.floor_mono (div_le_div_of_nonneg_right hxy hH.le)
  rcases hi.eq_or_lt with he|hi
  · refine min_le_min ?_ (by unfold stop start; rw [he])
    exact sub_nonneg.mp ((mul_nonneg (div_nonneg ht (Real.sqrt_nonneg _))
      (sub_nonneg.mpr hxy)).trans (lineSlope hQ hxy he))
  have hy := hx.trans hxy
  exact (min_le_right _ _).trans ((hQ ((advance hH hi).trans (bounds hH hy).1)).trans
    (above hQ hH ht hy))

theorem admissible (hQ : Monotone Q) (hr : ∀ x, Q x ∈ Icc (0:ℝ) 1)
    (hH : 0 < H) (ht : 0 ≤ τ) (he : ε ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    IsCenter s (center Q H u τ ε) := by
  have hm : Measurable (start H) := by
    unfold start index
    fun_prop
  have hn : Measurable (stop H) := hm.add_const _
  have hq := hQ.measurable
  have he' := sub_nonneg.mpr he.2
  refine ⟨?_,fun x hx y _ hxy => add_le_add
    (mul_le_mul_of_nonneg_left (ordered hQ hH ht hx.1.le hxy) he')
    (mul_le_mul_of_nonneg_left hxy he.1),fun x hx => ?_⟩
  · unfold center capped line rate
    fun_prop
  have h0 := (hr x).1.trans (above (u := u) hQ hH ht hx.1.le)
  have h1 : capped Q H u τ x ≤ 1 := (min_le_right _ _).trans (hr _).2
  exact ⟨add_nonneg (mul_nonneg he' h0) (mul_nonneg he.1 hx.1.le),
    (add_le_add (mul_le_of_le_one_right he' h1)
      (mul_le_of_le_one_right he.1 (by linarith [hx.2]))).trans_eq (by ring)⟩

theorem alternative (hQ : Monotone Q) (he : ε ∈ Icc (0:ℝ) 1)
    (hxy : x ≤ y) (hi : index H x = index H y) :
    (1-ε)*rate H u τ x*(y-x) ≤ center Q H u τ ε y - center Q H u τ ε x ∨
      capped Q H u τ y = Q (stop H x) := by
  have hu : stop H x = stop H y := by unfold stop start; rw [hi]
  rcases le_total (line Q H u τ y) (Q (stop H y)) with h|h
  · left
    unfold center
    have hy : capped Q H u τ y = line Q H u τ y := min_eq_left h
    have hx : capped Q H u τ x ≤ line Q H u τ x := min_le_left _ _
    rw [hy]
    linarith only [mul_le_mul_of_nonneg_left
      ((lineSlope (u := u) (τ := τ) hQ hxy hi).trans (sub_le_sub le_rfl hx))
      (sub_nonneg.mpr he.2),mul_le_mul_of_nonneg_left hxy he.1]
  right
  rw [hu,capped,min_eq_right h]

theorem pointwise (hQ : Monotone Q) (hr : ∀ x, Q x ∈ Icc (0:ℝ) 1)
    (hH : 0 < H) (hu : 0 < u) (ht : 0 ≤ τ) (he : ε ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    (Q x - center Q H u τ ε x)^2 ≤ 2*(τ*H)^2*(1/(u+x)) + 2*ε^2 := by
  have h := bounds hH hx.1
  have hm : 0 < u+x := add_pos_of_pos_of_nonneg hu hx.1
  have hp := (hx.1.trans_lt h.2)
  have he' := sub_nonneg.mpr he.2
  have hrate : rate H u τ x ≤ τ / Real.sqrt (u+x) :=
    div_le_div_of_nonneg_left ht (by positivity) (Real.sqrt_le_sqrt (add_le_add le_rfl h.2.le))
  have hd : |Q x - capped Q H u τ x| ≤ τ*H/Real.sqrt (u+x) := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (above hQ hH ht hx.1))]
    refine (sub_le_iff_le_add'.mpr (min_le_left (line Q H u τ x) _)).trans ?_
    have ht' : x-start H x ≤ H := by unfold stop at h; linarith [h.2]
    exact (mul_le_mul hrate ht' (sub_nonneg.mpr h.1)
      (div_nonneg ht (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hx' : |Q x-x| ≤ 1 := abs_le.mpr
    ⟨by linarith [(hr x).1,hx.2],by linarith [(hr x).2,hx.1]⟩
  have ha : |Q x - center Q H u τ ε x| ≤ τ*H/Real.sqrt (u+x) + ε := by
    rw [center,show Q x - ((1-ε)*capped Q H u τ x+ε*x) =
      (1-ε)*(Q x-capped Q H u τ x)+ε*(Q x-x) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg he']
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [he.1])).trans hd
    rw [abs_mul,abs_of_nonneg he.1]
    exact mul_le_of_le_one_right he.1 hx'
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans ?_
  have hh : (τ*H/Real.sqrt (u+x))^2 = (τ*H)^2*(1/(u+x)) := by
    rw [div_pow,Real.sq_sqrt hm.le]
    ring
  linarith only [hh,sq_nonneg (τ*H/Real.sqrt (u+x)-ε)]

theorem cost (hQ : Monotone Q) (hr : ∀ x, Q x ∈ Icc (0:ℝ) 1)
    (hH : 0 < H) (hu : 0 < u) (ht : 0 ≤ τ) (he : ε ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    rankDistanceSq s Q (center Q H u τ ε) ≤
      2*(τ*H)^2 * Real.log ((u+1)/u) + 2*ε^2 := by
  let P := fun x => 2*(τ*H)^2*(1/(u+x)) + 2*ε^2
  have hi : IntervalIntegrable (fun x => 1/(u+x)) volume 0 1 := by
    have hc : ContinuousOn (fun x => 1/(u+x)) (Icc (0:ℝ) 1) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun x hx => (add_pos_of_pos_of_nonneg hu hx.1).ne')
    exact (show ContinuousOn _ (uIcc (0:ℝ) 1) from by rwa [uIcc_of_le zero_le_one]).intervalIntegrable
  have hP : IntervalIntegrable P volume 0 1 := (hi.const_mul _).add intervalIntegrable_const
  have hu' : Ioo (0:ℝ) (1-s) ⊆ Ioc (0:ℝ) 1 :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc le_rfl (sub_le_self _ hs))
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := hx.1
    change 0 ≤ P x
    unfold P
    positivity
  unfold rankDistanceSq freeRanks
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hP.1.mono_set hu') ?_).trans
    ((setIntegral_mono_set hP.1 hn (.of_forall hu')).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pointwise hQ hr hH hu ht he (Ioc_subset_Icc_self (hu' hx))
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold P
  rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) u,
    add_zero,integral_one_div_of_pos hu (by positivity),sub_zero,one_mul]

theorem strict (hQ : Monotone Q) (hH : 0 < H) (ht : 0 ≤ τ)
    (he : ε ∈ Ioc (0:ℝ) 1) (hx : 0 ≤ x) (hxy : x < y) :
    center Q H u τ ε x < center Q H u τ ε y :=
  add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (ordered hQ hH ht hx hxy.le) (sub_nonneg.mpr he.2))
    (mul_lt_mul_of_pos_left hxy he.1)

theorem slope {v : ℝ} (hH : 0 < H) (hu : 0 < u) (ht : 0 ≤ τ)
    (h₁ : u ≤ v) (h₂ : H ≤ v) (hx : 0 ≤ x) (hy : x ≤ 2*v) :
    τ / (2*Real.sqrt v) ≤ rate H u τ x := by
  have hv := hH.trans_le h₂
  have hn := bounds hH hx
  have hp := hx.trans_lt hn.2
  unfold rate
  apply div_le_div_of_nonneg_left ht (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hv.le]
  unfold stop
  linarith only [hn.1,h₁,h₂,hy]

end
end SKSharp.Cap
