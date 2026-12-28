module
public import SX.Long.Statements.SpineFresh
public import UShortClip

namespace SKSharp.Long.Proofs

private lemma cl_abs_le (c x : ℝ) (hc : 0 ≤ c) : |SKUpper.clip c x| ≤ c := by
  unfold SKUpper.clip
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · apply max_le
    · linarith
    · exact min_le_left _ _

private lemma cl_zero (c : ℝ) (hc : 0 ≤ c) : SKUpper.clip c 0 = 0 := by
  unfold SKUpper.clip
  rw [min_eq_right hc, max_eq_right (show -c ≤ 0 by linarith)]

private lemma cl_of_ge (c x : ℝ) (hc : 0 ≤ c) (h : c ≤ x) : SKUpper.clip c x = c := by
  unfold SKUpper.clip
  rw [min_eq_left h, max_eq_right (show -c ≤ c by linarith)]

private lemma cl_of_le (c x : ℝ) (hc : 0 ≤ c) (h : x ≤ -c) : SKUpper.clip c x = -c := by
  unfold SKUpper.clip
  rw [min_eq_right (show x ≤ c by linarith), max_eq_left h]

private lemma cl_lip (c x y : ℝ) : |SKUpper.clip c x - SKUpper.clip c y| ≤ |x - y| := by
  unfold SKUpper.clip
  calc
    |max (-c) (min c x) - max (-c) (min c y)|
        ≤ max |(-c) - (-c)| |min c x - min c y| :=
          abs_max_sub_max_le_max _ _ _ _
    _ ≤ |x - y| := by
      have h := abs_min_sub_min_le_max c x c y
      simpa using h

private lemma cl_rad (b d y : ℝ) : |SKUpper.clip b y - SKUpper.clip d y| ≤ |b - d| := by
  unfold SKUpper.clip
  have hinner : |min b y - min d y| ≤ |b - d| := by
    have h := abs_min_sub_min_le_max b y d y
    simpa using h
  calc
    |max (-b) (min b y) - max (-d) (min d y)|
        ≤ max |(-b) - (-d)| |min b y - min d y| :=
          abs_max_sub_max_le_max _ _ _ _
    _ ≤ |b - d| := by
      apply max_le
      · have hneg : (-b) - (-d) = d - b := by ring
        rw [hneg, abs_sub_comm]
      · exact hinner

private lemma cl_tri (a b c d : ℝ) : |a + b + c - d| ≤ |a| + |b| + |c| + |d| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, le_abs_self b, le_abs_self c, le_abs_self d,
    neg_abs_le a, neg_abs_le b, neg_abs_le c, neg_abs_le d]

private lemma cl_key (H x x' : ℝ) (hH : 0 ≤ H) (hxx : |x| ≤ |x'|) :
    |x| * |SKUpper.clip H x - SKUpper.clip H x'| ≤ H * |x - x'| := by
  by_cases hx : |x| ≤ H
  · calc |x| * |SKUpper.clip H x - SKUpper.clip H x'|
          ≤ H * |SKUpper.clip H x - SKUpper.clip H x'| :=
            mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ H * |x - x'| := mul_le_mul_of_nonneg_left (cl_lip H x x') hH
  · replace hx : H < |x| := not_le.mp hx
    rcases le_total 0 x with h0 | h0 <;> rcases le_total 0 x' with h0' | h0'
    · have e1 : |x| = x := abs_of_nonneg h0
      have e2 : |x'| = x' := abs_of_nonneg h0'
      have h1 : H ≤ x := by linarith
      have h2 : H ≤ x' := by linarith
      rw [cl_of_ge H x hH h1, cl_of_ge H x' hH h2, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hH (abs_nonneg _)
    · have e1 : |x| = x := abs_of_nonneg h0
      have e2 : |x'| = -x' := abs_of_nonpos h0'
      have h1 : H ≤ x := by linarith
      have h2 : x' ≤ -H := by linarith
      have e3 : |x - x'| = x - x' := abs_of_nonneg (by linarith)
      have e4 : |SKUpper.clip H x - SKUpper.clip H x'| = 2 * H := by
        rw [cl_of_ge H x hH h1, cl_of_le H x' hH h2, show H - -H = 2 * H by ring]
        exact abs_of_nonneg (by linarith)
      rw [e1, e3, e4]
      nlinarith [mul_nonneg hH (show (0:ℝ) ≤ x - x' - 2 * x by linarith)]
    · have e1 : |x| = -x := abs_of_nonpos h0
      have e2 : |x'| = x' := abs_of_nonneg h0'
      have h1 : x ≤ -H := by linarith
      have h2 : H ≤ x' := by linarith
      have e3 : |x - x'| = x' - x := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (by linarith)
      have e4 : |SKUpper.clip H x - SKUpper.clip H x'| = 2 * H := by
        rw [cl_of_le H x hH h1, cl_of_ge H x' hH h2, show -H - H = -(2 * H) by ring, abs_neg]
        exact abs_of_nonneg (by linarith)
      rw [e1, e3, e4]
      nlinarith [mul_nonneg hH (show (0:ℝ) ≤ x' + x by linarith)]
    · have e1 : |x| = -x := abs_of_nonpos h0
      have e2 : |x'| = -x' := abs_of_nonpos h0'
      have h1 : x ≤ -H := by linarith
      have h2 : x' ≤ -H := by linarith
      rw [cl_of_le H x hH h1, cl_of_le H x' hH h2, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hH (abs_nonneg _)

private lemma cl_core (H B m x y x' y' : ℝ) (hH : 0 ≤ H) (hHB : H ≤ B) (hm : |m| ≤ H)
    (hxx : |x| ≤ |x'|) :
    |SKUpper.clip H x * SKUpper.clip (2 * |x| + B) y - m * y -
        (SKUpper.clip H x' * SKUpper.clip (2 * |x'| + B) y' - m * y')| ≤
      5 * B * (|x - x'| + |y - y'|) := by
  have hB : 0 ≤ B := le_trans hH hHB
  have hR : 0 ≤ 2 * |x| + B := by linarith [abs_nonneg x]
  have hsplit : SKUpper.clip H x * SKUpper.clip (2 * |x| + B) y - m * y -
        (SKUpper.clip H x' * SKUpper.clip (2 * |x'| + B) y' - m * y')
      = (SKUpper.clip H x - SKUpper.clip H x') * SKUpper.clip (2 * |x| + B) y
        + SKUpper.clip H x' * (SKUpper.clip (2 * |x| + B) y - SKUpper.clip (2 * |x| + B) y')
        + SKUpper.clip H x' * (SKUpper.clip (2 * |x| + B) y' - SKUpper.clip (2 * |x'| + B) y')
        - m * (y - y') := by ring
  have hT1 : |(SKUpper.clip H x - SKUpper.clip H x') * SKUpper.clip (2 * |x| + B) y|
      ≤ 2 * H * |x - x'| + B * |x - x'| := by
    rw [abs_mul]
    have h1 : |SKUpper.clip (2 * |x| + B) y| ≤ 2 * |x| + B := cl_abs_le _ _ hR
    have h2 := cl_key H x x' hH hxx
    have h3 : B * |SKUpper.clip H x - SKUpper.clip H x'| ≤ B * |x - x'| :=
      mul_le_mul_of_nonneg_left (cl_lip H x x') hB
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (SKUpper.clip H x - SKUpper.clip H x'))]
  have hT2 : |SKUpper.clip H x' * (SKUpper.clip (2 * |x| + B) y - SKUpper.clip (2 * |x| + B) y')|
      ≤ H * |y - y'| := by
    rw [abs_mul]
    exact mul_le_mul (cl_abs_le H x' hH) (cl_lip (2 * |x| + B) y y') (abs_nonneg _) hH
  have hr : |SKUpper.clip (2 * |x| + B) y' - SKUpper.clip (2 * |x'| + B) y'| ≤ 2 * |x - x'| := by
    refine le_trans (cl_rad (2 * |x| + B) (2 * |x'| + B) y') ?_
    have e : (2 * |x| + B) - (2 * |x'| + B) = 2 * (|x| - |x'|) := by ring
    rw [e, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x x') (by norm_num)
  have hT3 : |SKUpper.clip H x' * (SKUpper.clip (2 * |x| + B) y' - SKUpper.clip (2 * |x'| + B) y')|
      ≤ 2 * H * |x - x'| := by
    rw [abs_mul]
    have := mul_le_mul (cl_abs_le H x' hH) hr (abs_nonneg _) hH
    nlinarith [this]
  have hD : |m * (y - y')| ≤ H * |y - y'| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  rw [hsplit]
  refine le_trans (cl_tri _ _ _ _) ?_
  nlinarith [mul_le_mul_of_nonneg_right (show 4 * H + B ≤ 5 * B by linarith) (abs_nonneg (x - x')),
    mul_le_mul_of_nonneg_right (show 2 * H ≤ 5 * B by linarith) (abs_nonneg (y - y'))]

private lemma cm_bound (D : SKUpper.Trial) (H : ℝ) (hH : 0 ≤ H) (z : SKSharp.LongList) :
    |SKSharp.UpperFlank.clipMeanAt D H z.2| ≤ H :=
  SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le D H
    (SKSharp.UpperFlank.pairClipAt_abs_le D hH z.2)

private lemma cl_cont (c : ℝ) : Continuous (fun x : ℝ => SKUpper.clip c x) := by
  unfold SKUpper.clip
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma cl_joint (B : ℝ) :
    Continuous (fun p : ℝ × ℝ => SKUpper.clip (2 * |p.1| + B) p.2) := by
  unfold SKUpper.clip
  fun_prop

private lemma meas_true (D : SKUpper.Trial) (hρ : 0 < D.ρ) (H B : ℝ) :
    Measurable (fun u : SKSharp.LongList × ℝ × ℝ =>
      SKUpper.clip H u.2.1 * SKUpper.clip (2 * |u.2.1| + B) u.2.2 -
        SKSharp.UpperFlank.clipMeanAt D H u.1.2 * u.2.2) := by
  have hm1 : Measurable (fun u : SKSharp.LongList × ℝ × ℝ => SKUpper.clip H u.2.1) :=
    (cl_cont H).measurable.comp (measurable_fst.comp measurable_snd)
  have hm2 : Measurable (fun u : SKSharp.LongList × ℝ × ℝ =>
      SKUpper.clip (2 * |u.2.1| + B) u.2.2) :=
    (cl_joint B).measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
  have hm3 : Measurable (fun u : SKSharp.LongList × ℝ × ℝ =>
      SKSharp.UpperFlank.clipMeanAt D H u.1.2) :=
    (SKSharp.UpperFlank.clipMeanAt_measurable D hρ H).comp (measurable_snd.comp measurable_fst)
  have hm4 : Measurable (fun u : SKSharp.LongList × ℝ × ℝ => u.2.2) :=
    measurable_snd.comp measurable_snd
  exact (hm1.mul hm2).sub (hm3.mul hm4)

private lemma lip_false (d : SKSharp.Long.Row) (hd : SKSharp.Long.Spine.Data d) :
    Measurable (fun u : SKSharp.LongList × ℝ × ℝ => SKUpper.clip d.H u.2.1) ∧
    (∀ _z : SKSharp.LongList, SKUpper.clip d.H 0 = 0) ∧
    ∀ (_z : SKSharp.LongList) (x y x' y' : ℝ),
      |SKUpper.clip d.H x - SKUpper.clip d.H x'| ≤ 5 * 1 * (|x - x'| + |y - y'|) := by
  have hH : 0 ≤ d.H := hd.pos.1.le
  refine ⟨?_, fun _ => cl_zero d.H hH, ?_⟩
  · exact (cl_cont d.H).measurable.comp (measurable_fst.comp measurable_snd)
  · intro _ x y x' y'
    have h1 := cl_lip d.H x x'
    have h2 := abs_nonneg (x - x')
    have h3 := abs_nonneg (y - y')
    linarith

private lemma lip_true (d : SKSharp.Long.Row) (hd : SKSharp.Long.Spine.Data d) :
    Measurable (fun u : SKSharp.LongList × ℝ × ℝ =>
      SKUpper.clip d.H u.2.1 * SKUpper.clip (2 * |u.2.1| + d.B) u.2.2 -
        SKSharp.UpperFlank.clipMeanAt d.D d.H u.1.2 * u.2.2) ∧
    (∀ z : SKSharp.LongList, SKUpper.clip d.H 0 * SKUpper.clip (2 * |(0:ℝ)| + d.B) 0 -
        SKSharp.UpperFlank.clipMeanAt d.D d.H z.2 * 0 = 0) ∧
    ∀ (z : SKSharp.LongList) (x y x' y' : ℝ),
      |SKUpper.clip d.H x * SKUpper.clip (2 * |x| + d.B) y -
          SKSharp.UpperFlank.clipMeanAt d.D d.H z.2 * y -
        (SKUpper.clip d.H x' * SKUpper.clip (2 * |x'| + d.B) y' -
          SKSharp.UpperFlank.clipMeanAt d.D d.H z.2 * y')| ≤
        5 * d.B * (|x - x'| + |y - y'|) := by
  have hH : 0 ≤ d.H := hd.pos.1.le
  have hHB : d.H ≤ d.B := hd.pos.2.1
  refine ⟨meas_true d.D d.ht.1 d.H d.B, ?_, ?_⟩
  · intro z
    rw [cl_zero d.H hH]
    ring
  · intro z x y x' y'
    have hm := cm_bound d.D d.H hH z
    rcases le_total |x| |x'| with h | h
    · exact cl_core d.H d.B _ x y x' y' hH hHB hm h
    · have h2 := cl_core d.H d.B _ x' y' x y hH hHB hm h
      rw [abs_sub_comm x' x, abs_sub_comm y' y] at h2
      exact (abs_sub_comm _ _).trans_le h2

public theorem SpineLipschitzTest : SKSharp.Long.Spine.LipschitzTestStatement := by
  unfold SKSharp.Long.Spine.LipschitzTestStatement
  intro d hd b
  cases b
  · exact lip_false d hd
  · exact lip_true d hd

end SKSharp.Long.Proofs
