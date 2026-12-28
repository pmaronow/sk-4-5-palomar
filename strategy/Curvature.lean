module
public import Mathlib

@[expose] public section

open MeasureTheory Set

namespace SKSharp
noncomputable section

theorem twice_by_parts {a b : ℝ} {ψ ψ' ψ'' G G' G'' : ℝ → ℝ}
    (dψ : ∀ x ∈ uIcc a b, HasDerivAt ψ (ψ' x) x)
    (dψ' : ∀ x ∈ uIcc a b, HasDerivAt ψ' (ψ'' x) x)
    (dG : ∀ x ∈ uIcc a b, HasDerivAt G (G' x) x)
    (dG' : ∀ x ∈ uIcc a b, HasDerivAt G' (G'' x) x)
    (iψ'' : IntervalIntegrable ψ'' volume a b)
    (iG'' : IntervalIntegrable G'' volume a b)
    (h : ψ a = 0 ∧ ψ b = 0 ∧ ψ' a = 0 ∧ ψ' b = 0) :
    (∫ x in a..b, ψ'' x * G x) = ∫ x in a..b, ψ x * G'' x := by
  have iψ' : IntervalIntegrable ψ' volume a b :=
    (show ContinuousOn ψ' (uIcc a b) from
      fun x hx => (dψ' x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have iG' : IntervalIntegrable G' volume a b :=
    (show ContinuousOn G' (uIcc a b) from
      fun x hx => (dG' x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul dψ dG' iψ' iG''
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul dψ' dG iψ'' iG'
  obtain ⟨ha, hb, h'a, h'b⟩ := h
  rw [h1, h2, ha, hb, h'a, h'b]
  ring

open Polynomial in

def envelope : ℝ[X] := X^6 * (1-X)^6

open Polynomial

def seedP : ℝ[X] := derivative (derivative envelope)
def shapeP : ℝ[X] := derivative (derivative seedP)

def seed (x : ℝ) : ℝ := eval x seedP
def seedD (x : ℝ) : ℝ := eval x (derivative seedP)
def shape (x : ℝ) : ℝ := eval x shapeP
def shapeD (x : ℝ) : ℝ := eval x (derivative shapeP)
def shapeDD (x : ℝ) : ℝ := eval x (derivative (derivative shapeP))

theorem seedDeriv (x : ℝ) : HasDerivAt seed (seedD x) x := seedP.hasDerivAt x
theorem seedDeriv2 (x : ℝ) : HasDerivAt seedD (shape x) x :=
  (derivative seedP).hasDerivAt x
theorem shapeDeriv (x : ℝ) : HasDerivAt shape (shapeD x) x := shapeP.hasDerivAt x
theorem shapeDeriv2 (x : ℝ) : HasDerivAt shapeD (shapeDD x) x :=
  (derivative shapeP).hasDerivAt x

theorem seedCont : Continuous seed := seedP.continuous
theorem shapeCont : Continuous shape := shapeP.continuous
theorem shapeDDCont : Continuous shapeDD := (derivative (derivative shapeP)).continuous

private lemma expanded :
    envelope = X^6 - C 6*X^7 + C 15*X^8 - C 20*X^9 + C 15*X^10 - C 6*X^11 + X^12 := by
  simp only [envelope, map_ofNat]
  ring

theorem seedBoundary : seed 0 = 0 ∧ seed 1 = 0 ∧ seedD 0 = 0 ∧ seedD 1 = 0 := by
  norm_num [seed, seedD, seedP, expanded, derivative_C_mul_X_pow, derivative_X_pow]

theorem shapeBoundary : shape 0 = 0 ∧ shape 1 = 0 ∧ shapeD 0 = 0 ∧ shapeD 1 = 0 := by
  norm_num [shape, shapeD, shapeP, seedP, expanded, derivative_C_mul_X_pow, derivative_X_pow]

def shapeEnergy := ∫ x in (0:ℝ)..1, shape x ^ 2

theorem shapeEnergy_pos : 0 < shapeEnergy := by
  refine intervalIntegral.integral_pos zero_lt_one (shapeCont.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨1/2, by norm_num, ?_⟩
  norm_num [shape, shapeP, seedP, expanded, derivative_C_mul_X_pow, derivative_X_pow]

private theorem noAffine (p : ℝ[X])
    (h : eval 0 p = 0 ∧ eval 1 p = 0 ∧ eval 0 (derivative p) = 0 ∧
      eval 1 (derivative p) = 0) (a b : ℝ) :
    (∫ x in (0:ℝ)..1, eval x (derivative (derivative p)) * (a+b*x)) = 0 := by
  have d (x : ℝ) : HasDerivAt (fun t => a+b*t) b x := by
    simpa using ((hasDerivAt_id' x).const_mul b).const_add a
  have e (x : ℝ) : HasDerivAt (fun _ => b) (0:ℝ) x := hasDerivAt_const x b
  rw [twice_by_parts (fun x _ => p.hasDerivAt x) (fun x _ => (derivative p).hasDerivAt x)
      (fun x _ => d x) (fun x _ => e x) ((derivative (derivative p)).continuous.intervalIntegrable _ _)
      intervalIntegrable_const h]
  simp

theorem seedAffine (a b : ℝ) :
    (∫ x in (0:ℝ)..1, seed x * (a+b*x)) = 0 := by
  apply noAffine envelope _ a b
  norm_num [envelope,derivative_mul,derivative_pow]

theorem shapeAffine (a b : ℝ) :
    (∫ x in (0:ℝ)..1, shape x * (a+b*x)) = 0 :=
  noAffine seedP seedBoundary a b

def cutShape (x : ℝ) := shape (max 0 (min 1 x))

structure ShapeBound (M : ℝ) : Prop where
  pos : 0 < M
  size : ∀ x ∈ Icc (0:ℝ) 1, |shape x| ≤ M
  second : ∀ x ∈ Icc (0:ℝ) 1, |shapeDD x| ≤ M
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, |cutShape y - shape x| ≤ M * |y-x|

theorem shapeBound : ∃ M, ShapeBound M := by
  have hc : Continuous shapeD := (derivative shapeP).continuous
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (shapeCont.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (shapeDDCont.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0:ℝ) 1))
  let M := 1 + |A| + |B| + |C|
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_,?_,?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hA x hx).trans (by unfold M; linarith [le_abs_self A,abs_nonneg B,abs_nonneg C])
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hB x hx).trans (by unfold M; linarith [le_abs_self B,abs_nonneg A,abs_nonneg C])
  intro x hx y
  let z := max 0 (min 1 y)
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have h : ‖shape z - shape x‖ ≤ M * ‖z-x‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (shapeDeriv t).differentiableAt)
      (fun t ht => by
        rw [(shapeDeriv t).deriv]
        exact (hC t ht).trans (by unfold M; linarith [le_abs_self C,abs_nonneg A,abs_nonneg B]))
      (convex_Icc _ _) hx hz
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  have h1 := hx.1
  have h2 := hx.2
  unfold z
  rw [abs_le]
  constructor <;> grind [le_abs_self,neg_le_abs]

theorem slopeTest {G F : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (dG : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt G (F x) x)
    (hi : IntervalIntegrable F volume 0 1)
    (he : (∫ x in (0:ℝ)..1, |G x|) ≤ L/48) :
    ∃ x ∈ Icc (0:ℝ) 1, -(L/4) < F x := by
  by_contra! bad
  let w := fun x : ℝ => x - x^2
  have hw : Continuous w := by unfold w; fun_prop
  have hd (x : ℝ) : HasDerivAt w (1-2*x) x := by
    convert! (hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 2) using 1
    norm_num
  have hw' : Continuous (fun x : ℝ => 1-2*x) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hd x) dG (hw'.intervalIntegrable _ _) hi
  have h1 : (∫ x in (0:ℝ)..1, w x * F x) ≤ -(L/4) * (∫ x in (0:ℝ)..1, w x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hi.continuousOn_mul hw.continuousOn)
      ((hw.intervalIntegrable _ _).const_mul _)
    intro x hx
    rw [mul_comm (-(L/4))]
    exact mul_le_mul_of_nonneg_left (bad x hx) (by unfold w; nlinarith [hx.1,hx.2])
  have h2 : (∫ x in (0:ℝ)..1, (1-2*x)*G x) ≤ L/48 := by
    have hg : IntervalIntegrable G volume 0 1 :=
      (show ContinuousOn G (uIcc (0:ℝ) 1) from fun x hx =>
        (dG x hx).continuousAt.continuousWithinAt).intervalIntegrable
    refine (intervalIntegral.integral_mono_on zero_le_one (hg.continuousOn_mul hw'.continuousOn)
      hg.abs ?_).trans he
    intro x hx
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
  have hwv : (∫ x in (0:ℝ)..1, w x) = 1/6 := by
    unfold w
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),integral_id,integral_pow]
    norm_num
  rw [hwv,h,show w 0 = 0 by norm_num [w],show w 1 = 0 by norm_num [w]] at h1
  linarith

def projection (A : ℝ → ℝ) := ∫ x in (0:ℝ)..1, shape x * A x

theorem projectCDF {A G F H : ℝ → ℝ} {L a b w M K : ℝ}
    (hm : ShapeBound M) (hw : 1/4 ≤ w)
    (dG : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt G (F x) x)
    (dF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F (H x) x)
    (hi : IntervalIntegrable H volume 0 1) (hA : IntervalIntegrable A volume 0 1)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |H x - (a+b*x-L^2*w*A x)| ≤ K * L^4) :
    L^2 * |projection A| ≤ 4*M*((∫ x in (0:ℝ)..1, |G x|) + K*L^4) := by
  have hT := twice_by_parts (fun x _ => shapeDeriv x) (fun x _ => shapeDeriv2 x)
    dG dF (shapeDDCont.intervalIntegrable _ _) hi shapeBoundary
  have ho : |∫ x in (0:ℝ)..1, shapeDD x * G x| ≤ M * (∫ x in (0:ℝ)..1, |G x|) := by
    have hg : IntervalIntegrable G volume 0 1 :=
      (show ContinuousOn G (uIcc (0:ℝ) 1) from fun x hx =>
        (dG x hx).continuousAt.continuousWithinAt).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun x hx => ?_)
      (hg.abs.const_mul M)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hm.second x (Ioc_subset_Icc_self hx)) (abs_nonneg _)
  have hr : |∫ x in (0:ℝ)..1, (shape x * H x - shape x * (a+b*x)) +
      L^2*w*(shape x * A x)| ≤ M*(K*L^4) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M*(K*L^4)) ?_).trans
      (by norm_num)
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs,show shape x * H x - shape x*(a+b*x)+L^2*w*(shape x*A x) =
      shape x*(H x-(a+b*x-L^2*w*A x)) by ring, abs_mul]
    exact mul_le_mul (hm.size x hx') (he x hx') (abs_nonneg _) hm.pos.le
  have h₁ := hi.continuousOn_mul shapeCont.continuousOn
  have h₂ : IntervalIntegrable (fun x => shape x * (a+b*x)) volume 0 1 :=
    (show Continuous (fun x => shape x * (a+b*x)) from
    shapeCont.mul (by fun_prop)).intervalIntegrable 0 1
  have h₃ := hA.continuousOn_mul shapeCont.continuousOn
  rw [intervalIntegral.integral_add (h₁.sub h₂) (h₃.const_mul _),
    intervalIntegral.integral_sub h₁ h₂, shapeAffine, sub_zero,
    ← hT,intervalIntegral.integral_const_mul] at hr
  have hu := (abs_sub _ _).trans (add_le_add hr ho)
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0 ≤ L^2*w from
    mul_nonneg (sq_nonneg _) (by linarith))] at hu
  change L^2*w*|projection A| ≤ _ at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hw
    (mul_nonneg (sq_nonneg L) (abs_nonneg (projection A)))]

end
end SKSharp
