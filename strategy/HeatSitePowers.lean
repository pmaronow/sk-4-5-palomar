module
public import WeakClock
public import HeatLowerPairPrices

@[expose] public section

open Set SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup

theorem abs_pow_le_add (x y e : ℝ) (he : 0≤e) (h : |x|≤|y|+e) (m : ℕ) :
    |x|^m ≤ (2:ℝ)^m*(|y|^m+e^m) := by
  have hh : |x|≤2*max |y| e := h.trans (by linarith only [le_max_left |y| e,le_max_right |y| e])
  have hm : (max |y| e)^m ≤ |y|^m+e^m := by
    rw [max_def]
    split
    · exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · exact le_add_of_nonneg_right (pow_nonneg he _)
  exact (pow_le_pow_left₀ (abs_nonneg _) hh m).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (by positivity))

namespace SKRow

variable {n : ℕ} (hn : 0<n)
include hn

theorem restOverlap_difference_error (u v a : Configuration (n+1)) :
    |(overlap n (restConfiguration u) (restConfiguration a) - overlap n (restConfiguration v) (restConfiguration a)) -
      (overlap (n+1) u a - overlap (n+1) v a)| ≤ 4/(n+1:ℝ) := by
  have he : (overlap n (restConfiguration u) (restConfiguration a) - overlap n (restConfiguration v) (restConfiguration a)) -
      (overlap (n+1) u a - overlap (n+1) v a) =
    (overlap n (restConfiguration u) (restConfiguration a) - overlap (n+1) u a) -
      (overlap n (restConfiguration v) (restConfiguration a) - overlap (n+1) v a) := by ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (restOverlap_error hn u a) (restOverlap_error hn v a)).trans_eq (by ring))

theorem restOverlap_power (u v : Configuration (n+1)) (g : ℝ) {w : ℝ} (hw : 0<w) (m : ℕ) :
    |(overlap n (restConfiguration u) (restConfiguration v)-g)/w|^m ≤
      (2:ℝ)^m*(|(overlap (n+1) u v-g)/w|^m + (2/((n+1:ℝ)*w))^m) := by
  refine abs_pow_le_add _ _ _ (by positivity) ?_ m
  have h := abs_sub_le (overlap n (restConfiguration u) (restConfiguration v)) (overlap (n+1) u v) g
  rw [abs_div,abs_div,abs_of_nonneg hw.le]
  apply (div_le_div_of_nonneg_right h hw.le).trans
  rw [add_div,← div_div]
  exact (add_le_add (div_le_div_of_nonneg_right (restOverlap_error hn u v) hw.le) le_rfl).trans_eq (add_comm _ _)

theorem restOverlap_difference_square (u v a : Configuration (n+1)) :
    (overlap n (restConfiguration u) (restConfiguration a) - overlap n (restConfiguration v) (restConfiguration a))^2 ≤
      4*((overlap (n+1) u a - overlap (n+1) v a)^2 + (4/(n+1:ℝ))^2) := by
  let x := overlap n (restConfiguration u) (restConfiguration a) - overlap n (restConfiguration v) (restConfiguration a)
  let y := overlap (n+1) u a - overlap (n+1) v a
  have he : |x|≤|y|+4/(n+1:ℝ) := by
    have h := abs_sub_le x y 0
    rw [sub_zero,sub_zero] at h
    exact h.trans ((add_le_add (restOverlap_difference_error hn u v a) le_rfl).trans_eq (add_comm _ _))
  have h := abs_pow_le_add x y _ (by positivity) he 2
  simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using h

end SKRow

namespace CompactRow

theorem trial_rest_weight (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Set.Ioo (0:ℝ) 1) (clock : WeakClock D)
    (q : Level) (hq : q∈freeSupport D) {w : ℝ} (hw : 0<w) (m : ℕ) (u v : Configuration D.N) :
    let Q := ofTrial D hn hρ clock
    let U := castConfiguration hN u
    let V := castConfiguration hN v
    |(overlap n (SKRow.restConfiguration U) (SKRow.restConfiguration V)-Q.center q)/w|^m ≤
      (2:ℝ)^m*(|(overlap D.N u v-expectedSelfOverlap D q)/w|^m+(2/((D.N:ℝ)*w))^m) := by
  let Q := ofTrial D hn hρ clock
  have hc := (clock.2.2.2.2.2.2.2.2.2.2.1 q hq).1
  have hCast : (D.N:ℝ)=(n+1:ℝ) := by exact_mod_cast hN
  change |(overlap n (SKRow.restConfiguration (castConfiguration hN u))
    (SKRow.restConfiguration (castConfiguration hN v))-Q.center q)/w|^m ≤ _
  rw [show Q.center q=expectedSelfOverlap D q from (ofTrial_center D hn hN hρ clock q).trans hc,hCast]
  have h := SKRow.restOverlap_power hn (castConfiguration hN u) (castConfiguration hN v) (expectedSelfOverlap D q) hw m
  rwa [overlap_cast] at h

end CompactRow
end
end SKSharp.Heat
