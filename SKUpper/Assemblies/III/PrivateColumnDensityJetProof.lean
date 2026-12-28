module
public import SKUpper.Definitions.Receiving
public import SKUpper.Definitions.Tree
public import SKUpper.Statements.III.PrivateColumnEndpoint
public import SKUpper.Statements.III.PrivateColumnDensityJet
import SKUpper.Marked.ContinuationDensityConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open MeasureTheory Filter Set Function QuantitativePaper
open scoped Topology BigOperators NNReal ENNReal ContDiff
namespace SKUpper

private theorem measurable_deriv_section {A : Type*} [MeasurableSpace A]
    {f f' : ℝ → A → ℝ} (hf : ∀ t, Measurable (f t)) (t : ℝ)
    (hd : ∀ a, HasDerivAt (fun s => f s a) (f' t a) t) : Measurable (f' t) := by
  let h (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have h₀ : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1), ?_⟩
    exact Eventually.of_forall fun n => by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [h, hn]
  refine measurable_of_tendsto_metrizable
    (f := fun n a => (f (t + h n) a - f t a) / h n)
    (fun n => ((hf _).sub (hf _)).div_const _) (tendsto_pi_nhds.mpr fun a => ?_)
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp (hd a)).comp h₀).congr
    (fun n => by simp [div_eq_mul_inv, mul_comm])

private theorem integral_deriv {A : Type*} [MeasurableSpace A] {P : Measure A}
    {f f' : ℝ → A → ℝ} {B : A → ℝ} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hm : ∀ u, Measurable (f u)) (hm' : Measurable (f' t))
    (hi : Integrable (f t) P) (hB : Integrable B P)
    (hb : ∀ a u, u ∈ s → |f' u a| ≤ B a)
    (hd : ∀ a u, u ∈ s → HasDerivAt (fun r => f r a) (f' u a) u) :
    HasDerivAt (fun u => ∫ a, f u a ∂P) (∫ a, f' t a ∂P) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun u => (hm u).aestronglyMeasurable) hi
    hm'.aestronglyMeasurable
    (Eventually.of_forall fun a u hu => by simpa only [Real.norm_eq_abs] using hb a u hu)
    hB (Eventually.of_forall hd)).2

private theorem abs_integral_le {A : Type*} [MeasurableSpace A] {P : Measure A}
    {f B : A → ℝ} (hB : Integrable B P) (hb : ∀ a, |f a| ≤ B a) :
    |∫ a, f a ∂P| ≤ ∫ a, B a ∂P :=
  abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hB
      (Eventually.of_forall hb))

private def secondMoment (b u v : ℝ) : ℝ := v + b * u ^ 2
private def thirdMoment (b u v w : ℝ) : ℝ := w + 3 * b * u * v + b ^ 2 * u ^ 3

private structure TiltJet (b : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 3 f
  first : ∀ t, |deriv f t| ≤ 1
  second : ∀ t, |secondMoment b (deriv f t) (deriv (deriv f) t)| ≤ 2 - b
  third : ∀ t, |thirdMoment b (deriv f t) (deriv (deriv f) t)
    (deriv (deriv (deriv f)) t)| ≤ 9 - 8 * b

private theorem exp_derivatives {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (b : ℝ) :
    let E := fun t => Real.exp (b * f t)
    (deriv E = fun t => (b * E t) * deriv f t) ∧
    (deriv (deriv E) = fun t => (b * E t) * secondMoment b (deriv f t) (deriv (deriv f) t)) ∧
    (deriv (deriv (deriv E)) = fun t => (b * E t) *
      thirdMoment b (deriv f t) (deriv (deriv f) t) (deriv (deriv (deriv f)) t)) := by
  let E := fun t => Real.exp (b * f t)
  have d₀ (t : ℝ) : HasDerivAt E ((b * E t) * deriv f t) t := by
    convert (((hf.differentiable (by norm_num) t).hasDerivAt).const_mul b).exp using 1
    dsimp [E]
    ring
  have D₁ : deriv E = fun t => (b * E t) * deriv f t := funext fun t => (d₀ t).deriv
  have df : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have d₁ (t : ℝ) := (df.differentiable (by norm_num) t).hasDerivAt
  have d₂ (t : ℝ) := ((df.deriv' : ContDiff ℝ 1 (deriv (deriv f))).differentiable
    (by norm_num) t).hasDerivAt
  have h₂ : ∀ t, HasDerivAt (deriv E)
      ((b * E t) * secondMoment b (deriv f t) (deriv (deriv f) t)) t := by
    intro t
    rw [D₁]
    convert ((d₀ t).const_mul b).mul (d₁ t) using 1
    unfold secondMoment
    ring
  have D₂ := funext fun t => (h₂ t).deriv
  refine ⟨D₁, D₂, ?_⟩
  funext t
  rw [D₂]
  apply HasDerivAt.deriv
  convert ((d₀ t).const_mul b).mul ((d₂ t).add (((d₁ t).pow 2).const_mul b)) using 1
  · funext r
    rfl
  · simp only [thirdMoment, Pi.add_apply, Pi.pow_apply, E]
    norm_num
    ring

private theorem TiltJet.second_bound {b : ℝ} {f : ℝ → ℝ} (h : TiltJet b f)
    (hb : 0 ≤ b) (t : ℝ) : |deriv (deriv f) t| ≤ 2 := by
  have h₁ := h.first t
  have hs : (deriv f t) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (deriv f t)) h₁ 2
  calc
    _ = |secondMoment b (deriv f t) (deriv (deriv f) t) - b * (deriv f t) ^ 2| := by
      congr 1
      unfold secondMoment
      ring
    _ ≤ |secondMoment b (deriv f t) (deriv (deriv f) t)| + |b * (deriv f t) ^ 2| :=
      (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _)
    _ ≤ 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ b * (deriv f t) ^ 2)]
      linarith [h.second t, mul_le_mul_of_nonneg_left hs hb]

private theorem TiltJet.lower {b c : ℝ} {f : ℝ → ℝ} (h : TiltJet b f)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) : TiltJet c f := by
  refine ⟨h.smooth, h.first, ?_, ?_⟩
  · intro t
    let u := deriv f t
    let v := deriv (deriv f) t
    have hs : u ^ 2 ≤ 1 := by
      have h₁ := h.first t
      change |u| ≤ 1 at h₁
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) h₁ 2
    calc
      |secondMoment c u v| = |secondMoment b u v - (b - c) * u ^ 2| := by
        congr 1
        unfold secondMoment
        ring
      _ ≤ |secondMoment b u v| + |(b - c) * u ^ 2| := (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _)
      _ ≤ 2 - c := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (b - c) * u ^ 2)]
        linarith [h.second t, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hcb)]
  · intro t
    let u := deriv f t
    let v := deriv (deriv f) t
    let w := deriv (deriv (deriv f)) t
    have hu : |u| ≤ 1 := h.first t
    have hv : |v| ≤ 2 := h.second_bound (hc.trans hcb) t
    have hu3 : |u ^ 3| ≤ 1 := by
      rw [abs_pow]
      simpa using (pow_le_pow_left₀ (abs_nonneg u) hu 3)
    have hcv : |3 * u * v + (b + c) * u ^ 3| ≤ 8 := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ (3 : ℝ) by norm_num),
        abs_of_nonneg (show 0 ≤ b + c by linarith)]
      have h₁ : 3 * |u| * |v| ≤ 3 * 1 * 2 :=
        mul_le_mul (by linarith) hv (abs_nonneg _) (by norm_num)
      linarith [mul_le_mul (show b + c ≤ 2 by linarith) hu3 (abs_nonneg _) (by norm_num)]
    calc
      |thirdMoment c u v w| =
          |thirdMoment b u v w - (b - c) * (3 * u * v + (b + c) * u ^ 3)| := by
        congr 1
        unfold thirdMoment
        ring
      _ ≤ |thirdMoment b u v w| + |(b - c) * (3 * u * v + (b + c) * u ^ 3)| :=
        (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _)
      _ ≤ 9 - 8 * c := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcb)]
        linarith [h.third t, mul_le_mul_of_nonneg_left hcv (sub_nonneg.mpr hcb)]

private theorem TiltJet.third_bound {b : ℝ} {f : ℝ → ℝ} (h : TiltJet b f)
    (hb : b ∈ Icc (0 : ℝ) 1) (t : ℝ) : |deriv (deriv (deriv f)) t| ≤ 9 := by
  simpa [thirdMoment] using (h.lower (c := 0) le_rfl hb.1 hb.2).third t

private theorem tiltJet_of_exp {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {b : ℝ}
    (hb : 0 < b)
    (h₁ : ∀ t, |deriv (fun u => Real.exp (b * f u)) t| ≤ b * Real.exp (b * f t))
    (h₂ : ∀ t, |deriv (deriv (fun u => Real.exp (b * f u))) t| ≤
      b * (2 - b) * Real.exp (b * f t))
    (h₃ : ∀ t, |deriv (deriv (deriv (fun u => Real.exp (b * f u)))) t| ≤
      b * (9 - 8 * b) * Real.exp (b * f t)) : TiltJet b f := by
  obtain ⟨r₁, r₂, r₃⟩ := exp_derivatives hf b
  have hp (t : ℝ) : 0 < b * Real.exp (b * f t) := mul_pos hb (Real.exp_pos _)
  refine ⟨hf, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have ht := h₁ t
    rw [r₁, abs_mul, abs_of_pos (hp t)] at ht
    exact le_of_mul_le_mul_left (by simpa using ht) (hp t)
  · have ht := h₂ t
    rw [r₂, abs_mul, abs_of_pos (hp t)] at ht
    exact le_of_mul_le_mul_left (by convert ht using 1; ring) (hp t)
  · have ht := h₃ t
    rw [r₃, abs_mul, abs_of_pos (hp t)] at ht
    exact le_of_mul_le_mul_left (by convert ht using 1; ring) (hp t)

private def diffSection {A : Type*} (n : ℕ) (f : ℝ → A → ℝ) (t : ℝ) (a : A) :=
  (deriv^[n] (fun u => f u a)) t

private theorem contDiff_of_deriv {n : ℕ} {f f' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : ContDiff ℝ (n : ℕ∞ω) f') :
    ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hd t).differentiableAt, by simp, (funext fun t => (hd t).deriv) ▸ hc⟩

private theorem integral_contDiff {A : Type*} [MeasurableSpace A] {P : Measure A}
    (n : ℕ) (f : ℝ → A → ℝ)
    (hc : ∀ a, ContDiff ℝ (n : ℕ∞ω) (fun t => f t a)) (hm : ∀ t, Measurable (f t))
    (hB : ∀ t : ℝ, ∃ B : A → ℝ, Integrable B P ∧
      ∀ u ∈ Metric.ball t 1, ∀ a k, k ≤ n → |diffSection k f u a| ≤ B a) :
    ContDiff ℝ (n : ℕ∞ω) (fun t => ∫ a, f t a ∂P) ∧
    ∀ k ≤ n, (deriv^[k] (fun t => ∫ a, f t a ∂P)) =
      fun t => ∫ a, diffSection k f t a ∂P := by
  induction n generalizing f with
  | zero =>
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => ?_), ?_⟩
    · obtain ⟨B, Bi, Bb⟩ := hB t
      apply continuousAt_of_dominated (Eventually.of_forall fun u => (hm u).aestronglyMeasurable)
        _ Bi (Eventually.of_forall fun a => (hc a).continuous.continuousAt)
      filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with u hu
      exact Eventually.of_forall fun a => by
        simpa [diffSection, Real.norm_eq_abs] using Bb u hu a 0 (Nat.zero_le _)
    · intro k hk
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      rfl
  | succ n ih =>
    let f' := diffSection 1 f
    have hi (t : ℝ) : Integrable (f t) P := by
      obtain ⟨B, Bi, Bb⟩ := hB t
      exact Bi.mono' (hm t).aestronglyMeasurable
        (Eventually.of_forall fun a => by
          simpa [diffSection, Real.norm_eq_abs] using
            Bb t (Metric.mem_ball_self zero_lt_one) a 0 (Nat.zero_le _))
    have hdf (a : A) (t : ℝ) : HasDerivAt (fun u => f u a) (f' t a) t :=
      ((hc a).differentiable (by simp) t).hasDerivAt
    have hm' (t : ℝ) : Measurable (f' t) := measurable_deriv_section hm t (fun a => hdf a t)
    have hd (t : ℝ) : HasDerivAt (fun u => ∫ a, f u a ∂P) (∫ a, f' t a ∂P) t := by
      obtain ⟨B, Bi, Bb⟩ := hB t
      exact integral_deriv (Metric.ball_mem_nhds t zero_lt_one) hm (hm' t) (hi t) Bi
        (fun a u hu => Bb u hu a 1 (Nat.succ_le_succ (Nat.zero_le n))) (fun a u _ => hdf a u)
    have hshift (k : ℕ) (t : ℝ) (a : A) :
        diffSection k f' t a = diffSection (k + 1) f t a := by
      simp only [f', diffSection, Function.iterate_succ_apply, Function.iterate_zero_apply]
    have hB' (t : ℝ) : ∃ B : A → ℝ, Integrable B P ∧
        ∀ u ∈ Metric.ball t 1, ∀ a k, k ≤ n → |diffSection k f' u a| ≤ B a := by
      obtain ⟨B, Bi, Bb⟩ := hB t
      exact ⟨B, Bi, fun u hu a k hk => hshift k u a ▸ Bb u hu a (k+1) (Nat.succ_le_succ hk)⟩
    have hc' (a : A) : ContDiff ℝ (n : ℕ∞ω) (fun t => f' t a) := by
      apply ContDiff.deriv'
      simpa only [Nat.cast_succ] using hc a
    obtain ⟨hcI, hEq⟩ := ih f' hc' hm' hB'
    refine ⟨contDiff_of_deriv hd hcI, ?_⟩
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      rw [Function.iterate_succ_apply, (funext fun t => (hd t).deriv), hEq k (Nat.le_of_succ_le_succ hk)]
      simp_rw [hshift]

private theorem lipschitz_of_abs_deriv {f : ℝ → ℝ} {C : ℝ≥0}
    (hd : Differentiable ℝ f) (hb : ∀ t, |deriv f t| ≤ (C : ℝ)) : LipschitzWith C f :=
  lipschitzWith_of_nnnorm_deriv_le hd (fun t => by
    simpa only [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs] using hb t)

private theorem TiltJet.average_log {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) {u : ℝ → A → ℝ}
    (h : ∀ a, TiltJet b (fun t => u t a)) (hm : ∀ t, Measurable (u t))
    (hi : ∀ t, Integrable (fun a => Real.exp (b * u t a)) P) :
    TiltJet b (fun t => Real.log (∫ a, Real.exp (b * u t a) ∂P) / b) := by
  let E := fun t a => Real.exp (b * u t a)
  let I := fun t => ∫ a, E t a ∂P
  have he (t : ℝ) (a : A) : 0 < E t a := Real.exp_pos _
  have hbE (t : ℝ) (a : A) : 0 ≤ b * E t a := mul_nonneg hb.1.le (he t a).le
  have hc (a : A) : ContDiff ℝ 3 (fun t => E t a) := (contDiff_const.mul (h a).smooth).exp
  have hE1 (t : ℝ) (a : A) : |diffSection 1 E t a| ≤ b * E t a := by
    change |deriv (fun t => E t a) t| ≤ _
    rw [(exp_derivatives (h a).smooth b).1, abs_mul, abs_of_nonneg (hbE t a)]
    simpa using mul_le_mul_of_nonneg_left ((h a).first t) (hbE t a)
  have hE2 (t : ℝ) (a : A) : |diffSection 2 E t a| ≤ b * (2 - b) * E t a := by
    change |deriv (deriv (fun t => E t a)) t| ≤ _
    rw [(exp_derivatives (h a).smooth b).2.1, abs_mul,
      abs_of_nonneg (hbE t a)]
    simpa only [mul_right_comm] using mul_le_mul_of_nonneg_left ((h a).second t)
      (hbE t a)
  have hE3 (t : ℝ) (a : A) : |diffSection 3 E t a| ≤ b * (9 - 8*b) * E t a := by
    change |deriv (deriv (deriv (fun t => E t a))) t| ≤ _
    rw [(exp_derivatives (h a).smooth b).2.2, abs_mul,
      abs_of_nonneg (hbE t a)]
    simpa only [mul_right_comm] using mul_le_mul_of_nonneg_left ((h a).third t)
      (hbE t a)
  have hElocal (t : ℝ) : ∃ B : A → ℝ, Integrable B P ∧
      ∀ v ∈ Metric.ball t 1, ∀ a k, k ≤ 3 → |diffSection k E v a| ≤ B a := by
    refine ⟨fun a => (9 * Real.exp 1) * E t a, (hi t).const_mul _, ?_⟩
    intro v hv a k hk
    have hl := lipschitz_of_abs_deriv (C := 1) ((h a).smooth.differentiable (by norm_num))
      (h a).first
    have hdist := hl.dist_le_mul v t
    have huv : u v a - u t a ≤ 1 := by
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
      exact (le_abs_self _).trans (hdist.trans (Metric.mem_ball.mp hv).le)
    have hEt : E v a ≤ Real.exp 1 * E t a := by
      rw [show Real.exp 1 * E t a = Real.exp (1 + b * u t a) from (Real.exp_add _ _).symm]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left huv hb.1.le, hb.2]
    have hB : |diffSection k E v a| ≤ 9 * E v a := by
      interval_cases k
      · change |E v a| ≤ _
        rw [abs_of_pos (Real.exp_pos _)]
        linarith [show 0 ≤ E v a from (Real.exp_pos _).le]
      · exact (hE1 v a).trans (mul_le_mul_of_nonneg_right (by linarith [hb.2]) (Real.exp_pos _).le)
      · exact (hE2 v a).trans (mul_le_mul_of_nonneg_right
          (by nlinarith [hb.2, sq_nonneg (b-1)]) (Real.exp_pos _).le)
      · exact (hE3 v a).trans (mul_le_mul_of_nonneg_right
          (by nlinarith [hb.2, sq_nonneg b]) (Real.exp_pos _).le)
    exact hB.trans (by linarith)
  obtain ⟨hI, hD⟩ := integral_contDiff (P := P) 3 E hc
    (fun t => (measurable_const.mul (hm t)).exp) hElocal
  have hPos (t : ℝ) : 0 < I t := integral_exp_pos (hi t)
  let U := fun t => Real.log (I t) / b
  have hU : ContDiff ℝ 3 U := (hI.log (fun t => (hPos t).ne')).div_const b
  have heq : (fun t => Real.exp (b * U t)) = I := by
    funext t
    change Real.exp (b * (Real.log (I t) / b)) = I t
    rw [show b * (Real.log (I t) / b) = Real.log (I t) by field_simp [hb.1.ne'],
      Real.exp_log (hPos t)]
  have heqt (t : ℝ) : Real.exp (b * U t) = I t := congrFun heq t
  apply tiltJet_of_exp hU hb.1 <;> rw [heq] <;> intro t <;> rw [heqt t]
  · rw [show deriv I = _ from hD 1 (by decide)]
    simpa only [integral_const_mul] using abs_integral_le ((hi t).const_mul b) (hE1 t)
  · rw [show deriv (deriv I) = _ from hD 2 (by decide)]
    simpa only [integral_const_mul] using
      abs_integral_le ((hi t).const_mul (b * (2 - b))) (hE2 t)
  · rw [show deriv (deriv (deriv I)) = _ from hD 3 (by decide)]
    simpa only [integral_const_mul] using
      abs_integral_le ((hi t).const_mul (b * (9 - 8*b))) (hE3 t)

private theorem terminal_tilt_jet {S : Type*} [Fintype S] [Nonempty S]
    (a c : S → ℝ) (hc : ∀ σ, |c σ| ≤ 1) :
    TiltJet 1 (fun t => Real.log (∑ σ, Real.exp (a σ + t * c σ))) := by
  let Z := fun t => ∑ σ, Real.exp (a σ + t * c σ)
  have hZ (t : ℝ) : 0 < Z t := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hC : ContDiff ℝ 3 Z := by
    unfold Z
    fun_prop
  have hD (k : ℕ) : deriv^[k] Z = fun t => ∑ σ, (c σ)^k * Real.exp (a σ + t * c σ) := by
    induction k with
    | zero => simp [Z]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext t
      apply HasDerivAt.deriv
      apply HasDerivAt.fun_sum
      intro σ _
      have hs : HasDerivAt (fun t : ℝ => a σ + t * c σ) (c σ) t := by
        have hd : HasDerivAt (fun u : ℝ => u * c σ) (c σ) t := by
          simpa only [id, one_mul] using (hasDerivAt_id t).mul_const (c σ)
        exact hd.const_add (a σ)
      convert hs.exp.const_mul ((c σ)^n) using 1
      ring
  have hB (k : ℕ) (t : ℝ) : |(deriv^[k] Z) t| ≤ Z t := by
    rw [hD]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (by simpa using pow_le_pow_left₀ (abs_nonneg (c σ)) (hc σ) k)
  have hf : ContDiff ℝ 3 (fun t => Real.log (Z t)) := hC.log fun t => (hZ t).ne'
  apply tiltJet_of_exp hf (by norm_num)
  all_goals simp_rw [one_mul, Real.exp_log (hZ _)]
  · exact hB 1
  · intro t
    norm_num
    exact hB 2 t
  · norm_num
    exact hB 3

private theorem column_energy_affine (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (x : Fin (D.N + 1) → ℝ) (σ : Configuration (D.N + 1)) (t : ℝ) :
    rowEnergy (columnRow D (columnDirection i t)) g x σ =
      rowEnergy (columnRow D 0) g x σ +
        t * (columnProbeSpin D σ * Paper.spinSign (columnOldSpins D σ i)) := by
  classical
  let e₀ : Edge (D.N + 1) :=
    ⟨(i.castSucc, ⟨D.N, Nat.lt_succ_self _⟩), i.isLt⟩
  have hb (e : Edge (D.N + 1)) :
      (columnRow D (columnDirection i t)).bondShift e = if e = e₀ then t else 0 := by
    by_cases he : e = e₀
    · subst e
      simp [columnRow, columnDirection, e₀]
    · rw [ite_eq_right he]
      unfold columnRow
      dsimp only
      split
      · rename_i h
        apply ite_eq_right
        intro hi
        apply he
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun j : Fin D.N => j.val) hi
        · exact Fin.ext h.2
      · rfl
  have hz (e : Edge (D.N + 1)) : (columnRow D 0).bondShift e = 0 := by
    unfold columnRow
    dsimp only
    split <;> rfl
  have hv (e : Edge (D.N + 1)) :
      (columnRow D (columnDirection i t)).bondVar e = (columnRow D 0).bondVar e := rfl
  have hsum :
      (∑ e : Edge (D.N + 1), (if e = e₀ then t else 0) *
        Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) =
        t * Paper.spinSign (columnOldSpins D σ i) * columnProbeSpin D σ := by
    rw [Finset.sum_eq_single e₀]
    · simp [e₀, columnOldSpins, columnProbeSpin]
    · intro e _ he
      simp [he]
    · simp
  simp only [rowEnergy, hb, hz, hv, add_zero, add_mul, Finset.sum_add_distrib, hsum]
  ring

private theorem grid_level_antitone (a : Level) (k : ℕ) : Antitone (rowGridLevel a k) := by
  intro j l hjl
  apply monotone_projIcc
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hjl)
    (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg _)

private theorem grid_eq_marked {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) :
    gridPotential R g a k j = markedGridPotential R g (rowGridLevel a k) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    simp only [gridPotential, markedGridPotential, rowGridLevel] at ih ⊢
    simp_rw [ih]
    rfl

private def grid_mass (D : Trial) (a : Level) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => cdf D (rowGridLevel a k (j+1))

private theorem cdf_pos (D : Trial) (q : Level) : 0 < cdf D q :=
  D.floorRange.1.trans_le (scalarFloor_cdf_lower D.profile.property q.property.1)

private theorem grid_mass_bounds (D : Trial) (a : Level) (k j : ℕ) :
    grid_mass D a k j ∈ Ioc (0 : ℝ) 1 := by
  cases j
  · exact ⟨zero_lt_one, le_rfl⟩
  · exact ⟨cdf_pos D _, Paper.parisiCDF_le_one _ _⟩

private theorem grid_mass_step (D : Trial) (a : Level) (k j : ℕ) :
    grid_mass D a k (j+1) ≤ grid_mass D a k j := by
  cases j
  · exact Paper.parisiCDF_le_one _ _
  · exact Paper.parisiCDF_monotone _ (grid_level_antitone a k (Nat.le_succ _))

private theorem grid_tilt_jet (D : Trial) (i : Fin D.N)
    (hA : ∀ t, AdmissibleRow (columnRow D (columnDirection i t)))
    (g : Couplings (D.N+1)) (a : Level) (k j : ℕ) (x : Fin (D.N+1) → ℝ) :
    TiltJet (grid_mass D a k j)
      (fun t => gridPotential (columnRow D (columnDirection i t)) g a k j x) := by
  let R := fun t => columnRow D (columnDirection i t)
  induction j generalizing x with
  | zero =>
    simp only [grid_mass, gridPotential, column_energy_affine]
    exact terminal_tilt_jet _ _ (fun σ => by
      simp [abs_mul, columnProbeSpin, columnOldSpins])
  | succ j ih =>
    let l := rowGridLevel a k (j+1)
    let r := rowGridLevel a k j
    let b := grid_mass D a k (j+1)
    let X := fun w => edgeField (columnRow D 0) l x w r
    let U := fun t w => gridPotential (R t) g a k j (X w)
    have hb : b ∈ Ioc (0 : ℝ) 1 := grid_mass_bounds D a k (j+1)
    have hJ (w : VectorBrownianSample (D.N+1)) : TiltJet b (fun t => U t w) :=
      (ih (X w)).lower hb.1.le (grid_mass_step D a k j) (grid_mass_bounds D a k j).2
    have hX : Measurable X :=
      (measurable_edgeField_fixed (columnRow D 0) l r).comp
        (measurable_const.prodMk measurable_id)
    have hUm (t : ℝ) : Measurable (U t) := by
      unfold U
      rw [grid_eq_marked]
      exact (measurable_markedGridPotential (R t) g (rowGridLevel a k) j).comp hX
    have hUi (t : ℝ) :
        Integrable (fun w => Real.exp (b * U t w)) (vectorBrownianMeasure (D.N+1)) := by
      have hClock (p : Fin (D.N+1)) : Monotone ((R t).clock p) := ((hA t).2.2.2 p).2.1
      have hE := (rowAnnealed_brownian_tail (R t) hClock g l r
        (grid_level_antitone a k (Nat.le_succ j)) x).1
      refine hE.mono' ((measurable_const.mul (hUm t)).exp.aestronglyMeasurable)
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_left (gridPotential_le_rowAnnealedTail (R t) hClock
        g a k j (X w)) hb.1.le).trans
        (mul_le_of_le_one_left (rowAnnealedTail_nonneg (R t) hClock g r (X w)) hb.2)
    have H := TiltJet.average_log (P := vectorBrownianMeasure (D.N+1)) hb hJ hUm hUi
    change TiltJet b _
    simp only [gridPotential]
    change TiltJet b (fun t => if b = 0 then
      ∫ w, U t w ∂vectorBrownianMeasure (D.N+1) else
      Real.log (∫ w, Real.exp (b * U t w) ∂vectorBrownianMeasure (D.N+1)) / b)
    simpa only [ite_eq_right hb.1.ne'] using H

private theorem secant_estimate {f : ℝ → ℝ} (hf : Differentiable ℝ f) {C : ℝ≥0}
    (hC : LipschitzWith C (deriv f)) {x y : ℝ} (hxy : x ≠ y) :
    dist (slope f x y) (deriv f x) ≤ (C : ℝ) * dist y x := by
  obtain ⟨z, hz, hEq⟩ : ∃ z, dist z x ≤ dist y x ∧ deriv f z = slope f x y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope' f h hf.continuous.continuousOn hf.differentiableOn
      refine ⟨z, ?_, he⟩
      simp only [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1), abs_of_pos (sub_pos.mpr h)]
      linarith [hz.2]
    · obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope' f h hf.continuous.continuousOn hf.differentiableOn
      refine ⟨z, ?_, he.trans (slope_comm f y x)⟩
      simp only [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2), abs_of_neg (sub_neg.mpr h)]
      linarith [hz.1]
  rw [← hEq]
  exact (hC.dist_le_mul z x).trans (mul_le_mul_of_nonneg_left hz C.coe_nonneg)

private theorem limit_deriv {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ≥0}
    (hF : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hd : ∀ n, Differentiable ℝ (F n)) (hC : ∀ n, LipschitzWith C (deriv (F n))) :
    Differentiable ℝ f ∧ ∀ t, Tendsto (fun n => deriv (F n) t) atTop (𝓝 (deriv f t)) := by
  have hS (t z : ℝ) :
      Tendsto (fun n => slope (F n) t z) atTop (𝓝 (slope f t z)) := by
    simp only [slope_def_field]
    exact ((hF z).sub (hF t)).div_const _
  have hCc (t : ℝ) : CauchySeq (fun n => deriv (F n) t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ := ε / (4 * ((C : ℝ) + 1))
    have hden : 0 < 4 * ((C : ℝ) + 1) := by positivity
    have hδ : 0 < δ := div_pos hε hden
    let z := t + δ
    have htz : t ≠ z := by dsimp [z]; linarith
    have hdist : dist z t = δ := by simp [z, abs_of_pos hδ]
    have hnear (n : ℕ) : dist (slope (F n) t z) (deriv (F n) t) ≤ ε / 4 := by
      refine (secant_estimate (hd n) (hC n) htz).trans ?_
      rw [hdist]
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hS t z).cauchySeq (ε/2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hTri := dist_triangle4 (deriv (F m) t) (slope (F m) t z)
      (slope (F n) t z) (deriv (F n) t)
    have hm' := hnear m
    rw [dist_comm] at hm'
    linarith [hN m hm n hn, hnear n]
  have hD (t : ℝ) : HasDerivAt f (limUnder atTop fun n => deriv (F n) t) t ∧
      Tendsto (fun n => deriv (F n) t) atTop (𝓝 (limUnder atTop fun n => deriv (F n) t)) := by
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hCc t)
    rw [hg.limUnder_eq]
    refine ⟨hasDerivAt_iff_tendsto_slope.mpr ?_, hg⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hz : Tendsto (fun z : ℝ => (C : ℝ) * dist z t) (𝓝[≠] t) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ => (C : ℝ) * dist z t) :=
        continuous_const.mul (continuous_id.dist continuous_const)
      simpa using (hc.continuousAt (x := t)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {t}ᶜ))
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
    filter_upwards [self_mem_nhdsWithin (a := t) (s := {t}ᶜ)] with z hz'
    have htz : t ≠ z := Ne.symm (by simpa only [mem_compl_iff, mem_singleton_iff] using hz')
    exact le_of_tendsto ((hS t z).dist hg)
      (Eventually.of_forall fun n => secant_estimate (hd n) (hC n) htz)
  exact ⟨fun t => (hD t).1.differentiableAt, fun t => (hD t).1.deriv ▸ (hD t).2⟩

private theorem column_feature_jet (hL : RowLimitStatement) (D : Trial) (i : Fin D.N)
    (hA : ∀ t, AdmissibleRow (columnRow D (columnDirection i t)))
    (g : Couplings (D.N+1)) (a : Level) (x : Fin (D.N+1) → ℝ) :
    let f := columnFeatureProfile D i g a x
    ContDiff ℝ 2 f ∧ (∀ t, |deriv f t| ≤ 1) ∧ (∀ t, |deriv (deriv f) t| ≤ 2) := by
  let F := fun k t => gridPotential (columnRow D (columnDirection i t)) g a (2^k) (2^k) x
  let f := columnFeatureProfile D i g a x
  have hJ (k : ℕ) : TiltJet (grid_mass D a (2^k) (2^k)) (F k) :=
    grid_tilt_jet D i hA g a (2^k) (2^k) x
  have hF (t : ℝ) : Tendsto (fun k => F k t) atTop (𝓝 (f t)) :=
    (hL.1 _ _ (hA t)).1 g a x
  have hC (k : ℕ) : ContDiff ℝ 2 (deriv (F k)) := (hJ k).smooth.deriv'
  have h2 (k : ℕ) (t : ℝ) : |deriv (deriv (F k)) t| ≤ 2 :=
    (hJ k).second_bound (grid_mass_bounds D a (2^k) (2^k)).1.le t
  have h3 (k : ℕ) : LipschitzWith (9 : ℝ≥0) (deriv (deriv (F k))) :=
    lipschitz_of_abs_deriv ((hC k).differentiable_deriv_two) fun t =>
      (hJ k).third_bound ⟨(grid_mass_bounds D a _ _).1.le, (grid_mass_bounds D a _ _).2⟩ t
  have h1diff (k : ℕ) : Differentiable ℝ (deriv (F k)) := (hC k).differentiable (by norm_num)
  obtain ⟨hdf, hF'⟩ := limit_deriv hF
    (fun k => (hJ k).smooth.differentiable (by norm_num))
    (fun k => lipschitz_of_abs_deriv (C := 2) (h1diff k) (h2 k))
  obtain ⟨hdf', hF''⟩ := limit_deriv hF' h1diff h3
  have hcont : Continuous (deriv (deriv f)) := by
    apply LipschitzWith.continuous (K := (9 : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro u v
    exact le_of_tendsto ((hF'' u).dist (hF'' v)) (Eventually.of_forall fun k => (h3 k).dist_le_mul u v)
  exact ⟨contDiff_of_deriv (n := 1) (fun t => (hdf t).hasDerivAt)
      (contDiff_one_iff_deriv.mpr ⟨hdf', hcont⟩),
    fun t => le_of_tendsto (hF' t).abs (Eventually.of_forall fun k => (hJ k).first t),
    fun t => le_of_tendsto (hF'' t).abs (Eventually.of_forall fun k => h2 k t)⟩

private theorem row_potential_envelope (hL : RowLimitStatement)
    {m : ℕ} (R : CascadeRow m) (hA : AdmissibleRow R)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ rowPotential R g a x ∧
    rowPotential R g a x ≤ rowAnnealedTail R g a x := by
  have h := (hL.1 m R hA).1 g a x
  constructor
  · apply ge_of_tendsto h (Eventually.of_forall fun k => ?_)
    rw [grid_eq_marked]
    exact markedGridPotential_lower R hA g _ (grid_level_antitone a (2^k))
      (by simp [rowGridLevel]) _ x
  · apply le_of_tendsto h (Eventually.of_forall fun k => ?_)
    have he : rowGridLevel a (2^k) (2^k) = a := by
      unfold rowGridLevel
      rw [mul_div_cancel_right₀ _ (by positivity), sub_sub_cancel]
      exact projIcc_of_mem _ a.property
    simpa only [he] using
      gridPotential_le_rowAnnealedTail R (fun j => (hA.2.2.2 j).2.1) g a (2^k) (2^k) x

private theorem integrable_path_potential (hL : RowLimitStatement)
    {m : ℕ} (R : CascadeRow m) (hA : AdmissibleRow R)
    (g : Couplings m) (X : Level → Fin m → ℝ) (hX : Continuous X) :
    Integrable (fun z => rowPotential R g z (X z)) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  have hclock (j : Fin m) : Continuous (R.clock j) := (hA.2.2.2 j).2.2.choose_spec.continuous
  have henergy (σ : Configuration m) : Continuous (fun z => rowEnergy R g (X z) σ) := by
    unfold rowEnergy
    exact (continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp hX).mul continuous_const)).add continuous_const
  have hp : Continuous (fun z : Level => 1 + ∑ σ : Configuration m,
      Real.exp (rowEnergy R g (X z) σ)) :=
    continuous_const.add (continuous_finsetSum _ fun σ _ => Real.continuous_exp.comp (henergy σ))
  have hv : Continuous (fun z : Level => (∑ j, (R.clock j 1 - R.clock j z))/2) :=
    (continuous_finsetSum _ (fun j _ => continuous_const.sub (hclock j))).div_const _
  have hB : Continuous (fun z : Level => rowAnnealedTail R g z (X z) + rowBondAbsSum R g) :=
    ((hp.log (fun z => by positivity)).add hv).add continuous_const
  have hm : Measurable (fun z => rowPotential R g z (X z)) :=
    (hL.1 m R hA).2.1.comp (measurable_const.prodMk (measurable_id.prodMk hX.measurable))
  refine (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have h := row_potential_envelope hL R hA g z (X z)
  have hC : 0 ≤ rowBondAbsSum R g := by unfold rowBondAbsSum; positivity
  have hT := rowAnnealedTail_nonneg R (fun j => (hA.2.2.2 j).2.1) g z (X z)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private instance finite_freeMeasure (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite _ _

private theorem restricted_free_mass (D : Trial) (q : Level) :
    ((freeMeasure D).restrict (Ioo q 1)).real univ ≤ 1 := by
  change ((freeMeasure D).restrict (Ioo q 1) univ).toReal ≤ 1
  rw [Measure.restrict_apply_univ]
  calc
    _ ≤ (freeMeasure D univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
    _ ≤ 1 := by
      rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
        ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
      linarith [D.floorRange.1]

private theorem column_path_measurable (hL : RowLimitStatement) (D : Trial) (θ : Fin D.N → ℝ)
    (hA : AdmissibleRow (columnRow D θ)) (g : Couplings (D.N+1)) (q : Level)
    (x : Fin (D.N+1) → ℝ) :
    Measurable (fun z : VectorBrownianSample (D.N+1) × Level =>
      rowPotential (columnRow D θ) g z.2 (edgeField (columnRow D θ) q x z.1 z.2)) := by
  have hE : Measurable (fun z : VectorBrownianSample (D.N+1) × Level =>
      edgeField (columnRow D θ) q x z.1 z.2) :=
    (measurable_edgeField (columnRow D θ)
      (fun j => (hA.2.2.2 j).2.2.choose_spec.continuous.measurable)).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  exact (hL.1 _ _ hA).2.1.comp (measurable_const.prodMk (measurable_snd.prodMk hE))

private theorem terminal_energy_measurable (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N+1)) (q : Level) (x : Fin (D.N+1) → ℝ) :
    Measurable (fun y : ColumnFuture D =>
      rowEnergy (columnRow D θ) g (edgeField (columnRow D θ) q x y.1 1) y.2) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact (measurable_rowEnergy (columnRow D θ) σ).comp
    (measurable_const.prodMk ((measurable_edgeField_fixed (columnRow D θ) q 1).comp
      (measurable_const.prodMk measurable_id)))

private theorem child_log_measurable (hL : RowLimitStatement) (D : Trial) (θ : Fin D.N → ℝ)
    (hA : AdmissibleRow (columnRow D θ)) (g : Couplings (D.N+1)) (q : Level)
    (x : Fin (D.N+1) → ℝ) :
    Measurable (columnFutureLogLikelihood D θ g q x) := by
  have hI := (column_path_measurable hL D θ hA g q x).stronglyMeasurable.integral_prod_right'
    (ν := (freeMeasure D).restrict (Ioo q 1))
  exact ((terminal_energy_measurable D θ g q x).sub measurable_const).sub
    (hI.measurable.comp measurable_fst)

private theorem child_log_jet (hL : RowLimitStatement) (D : Trial) (i : Fin D.N)
    (hA : ∀ t, AdmissibleRow (columnRow D (columnDirection i t)))
    (g : Couplings (D.N+1)) (q : Level) (x : Fin (D.N+1) → ℝ) (y : ColumnFuture D) :
    let L := fun t => columnFutureLogLikelihood D (columnDirection i t) g q x y
    ContDiff ℝ 2 L ∧ deriv L 0 = columnChildScore D i g q x y ∧
      deriv (deriv L) 0 = columnChildLogHessian D i g q x y ∧
      (∀ t, |deriv L t| ≤ 3) ∧ (∀ t, |deriv (deriv L) t| ≤ 4) := by
  let R := fun t => columnRow D (columnDirection i t)
  let X := fun z => edgeField (columnRow D 0) q x y.1 z
  let A := columnFeatureProfile D i g q x
  let F := fun (t : ℝ) (z : Level) => columnFeatureProfile D i g z (X z) t
  let ν := (freeMeasure D).restrict (Ioo q 1)
  let J := fun t => ∫ z, F t z ∂ν
  have hνmass : ν.real univ ≤ 1 := restricted_free_mass D q
  let e := rowEnergy (columnRow D 0) g (X 1) y.2
  let c := columnProbeSpin D y.2 * Paper.spinSign (columnOldSpins D y.2 i)
  have hA' := column_feature_jet hL D i hA g q x
  have hF (z : Level) := column_feature_jet hL D i hA g z (X z)
  have hX : Continuous X :=
    continuous_edgeField_level (R 0) (fun j => ((hA 0).2.2.2 j).2.2.choose_spec.continuous) q x y.1
  have hFi (t : ℝ) : Integrable (F t) ν :=
    (integrable_path_potential hL (R t) (hA t) g X hX).restrict
  have hFm (t : ℝ) : Measurable (F t) :=
    (column_path_measurable hL D (columnDirection i t) (hA t) g q x).comp
      (measurable_const.prodMk measurable_id)
  have hB (t : ℝ) : ∃ B : Level → ℝ, Integrable B ν ∧
      ∀ u ∈ Metric.ball t 1, ∀ z k, k ≤ 2 → |diffSection k F u z| ≤ B z := by
    refine ⟨fun z => |F t z| + 2, (hFi t).abs.add (integrable_const 2), ?_⟩
    intro u hu z k hk
    have hLips := lipschitz_of_abs_deriv (C := 1) ((hF z).1.differentiable (by norm_num))
      (hF z).2.1
    have hDist := (hLips.dist_le_mul u t).trans (by simpa using (Metric.mem_ball.mp hu).le)
    have hFTC : |F u z - F t z| ≤ 1 := by simpa only [Real.dist_eq] using hDist
    interval_cases k
    · change |F u z| ≤ |F t z| + 2
      have hh := abs_add_le (F u z - F t z) (F t z)
      rw [sub_add_cancel] at hh
      linarith
    · exact ((hF z).2.1 u).trans (by dsimp; linarith [abs_nonneg (F t z)])
    · exact ((hF z).2.2 u).trans (by dsimp; linarith [abs_nonneg (F t z)])
  obtain ⟨hJ, hJdiff⟩ := integral_contDiff (P := ν) 2 F (fun z => (hF z).1) hFm hB
  have hJ1 : deriv J = fun t => ∫ z, deriv (fun s => F s z) t ∂ν := hJdiff 1 (by decide)
  have hJ2 : deriv (deriv J) = fun t => ∫ z, deriv (deriv (fun s => F s z)) t ∂ν :=
    hJdiff 2 (by decide)
  have hJb1 (t : ℝ) : |deriv J t| ≤ 1 := by
    rw [hJ1]
    exact (abs_integral_le (integrable_const 1) (fun z => (hF z).2.1 t)).trans
      (by simpa only [integral_const, smul_eq_mul, mul_one] using hνmass)
  have hJb2 (t : ℝ) : |deriv (deriv J) t| ≤ 2 := by
    rw [hJ2]
    refine (abs_integral_le (integrable_const 2) (fun z => (hF z).2.2 t)).trans ?_
    rw [integral_const, smul_eq_mul]
    linarith
  have hL_eq : (fun t => columnFutureLogLikelihood D (columnDirection i t) g q x y) =
      fun t => e + t * c - cdf D q * A t - J t := by
    funext t
    unfold columnFutureLogLikelihood
    dsimp only
    rw [column_energy_affine]
    rfl
  have hc : |c| ≤ 1 := by simp [c, abs_mul, columnProbeSpin, columnOldSpins]
  have hE (t : ℝ) : HasDerivAt (fun u => e + u * c) c t := by
    have hc' : HasDerivAt (fun u : ℝ => u * c) c t := by
      simpa only [id, one_mul] using (hasDerivAt_id t).mul_const c
    exact hc'.const_add e
  have hD1 : deriv (fun t => e + t * c - cdf D q * A t - J t) =
      fun t => c - cdf D q * deriv A t - deriv J t := by
    funext t
    exact (((hE t).sub (((hA'.1.differentiable (by norm_num) t).hasDerivAt).const_mul _)).sub
      (hJ.differentiable (by norm_num) t).hasDerivAt).deriv
  have hD2 : deriv (fun t => c - cdf D q * deriv A t - deriv J t) =
      fun t => 0 - cdf D q * deriv (deriv A) t - deriv (deriv J) t := by
    funext t
    exact (((hasDerivAt_const t c).sub
      ((hA'.1.differentiable_deriv_two t).hasDerivAt.const_mul _)).sub
      (hJ.differentiable_deriv_two t).hasDerivAt).deriv
  rw [hL_eq]
  refine ⟨((contDiff_const.add (contDiff_id.mul contDiff_const)).sub
    (contDiff_const.mul hA'.1)).sub hJ, ?_, ?_, ?_, ?_⟩
  · rw [hD1, hJ1]
    rfl
  · rw [hD1, hD2, hJ2]
    rfl
  · intro t
    rw [hD1]
    have hx : |cdf D q * deriv A t| ≤ 1 := by
      rw [abs_mul, abs_of_pos (cdf_pos D q)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans (hA'.2.1 t)
    have h₁ := (abs_sub_le (c - cdf D q * deriv A t) 0 (deriv J t))
    have h₂ := abs_sub_le c 0 (cdf D q * deriv A t)
    simp only [sub_zero, zero_sub, abs_neg] at h₁ h₂
    linarith [hJb1 t]
  · intro t
    rw [hD1, hD2]
    have hx : |cdf D q * deriv (deriv A) t| ≤ 2 := by
      rw [abs_mul, abs_of_pos (cdf_pos D q)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans (hA'.2.2 t)
    have h₁ := abs_sub_le (- (cdf D q * deriv (deriv A) t)) 0 (deriv (deriv J) t)
    simp only [zero_sub, abs_neg, sub_zero] at h₁ ⊢
    linarith [hJb2 t]

private theorem integrable_child_density (hL : RowLimitStatement) (D : Trial) (θ : Fin D.N → ℝ)
    (hA : AdmissibleRow (columnRow D θ)) (g : Couplings (D.N+1)) (q : Level)
    (x : Fin (D.N+1) → ℝ) :
    Integrable (fun y => Real.exp (columnFutureLogLikelihood D θ g q x y))
      (columnFutureReference D) := by
  let R := columnRow D θ
  let C := rowBondAbsSum R g
  let X := fun w z => edgeField R q x w z
  let E := fun w => Real.exp (rowAnnealedTail R g 1 (X w 1))
  let ν := (freeMeasure D).restrict (Ioo q 1)
  have hC : 0 ≤ C := by unfold C rowBondAbsSum; positivity
  have hclock (j : Fin (D.N+1)) : Monotone (R.clock j) := (hA.2.2.2 j).2.1
  have hE : Integrable E (vectorBrownianMeasure (D.N+1)) :=
    (rowAnnealed_brownian_tail R hclock g q 1 q.property.2 x).1
  have hEref : Integrable (fun y : ColumnFuture D => E y.1) (columnFutureReference D) := by
    simpa only [columnFutureReference, mul_one] using hE.mul_prod
      (integrable_const (μ := (Measure.count : Measure (Configuration (D.N+1)))) (1 : ℝ))
  refine (hEref.const_mul (Real.exp (2*C))).mono'
    ((child_log_measurable hL D θ hA g q x).exp.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro y
  have hstart := (row_potential_envelope hL R hA g q x).1
  have hterm₁ : -C ≤ cdf D q * rowPotential R g q x := by
    have h₁ := mul_le_mul_of_nonneg_left hstart (cdf_pos D q).le
    have h₂ := mul_le_of_le_one_left hC (Paper.parisiCDF_le_one D.profile.val (q : ℝ))
    change cdf D q * (-C) ≤ cdf D q * rowPotential R g q x at h₁
    change cdf D q * C ≤ C at h₂
    linarith
  have hX : Continuous (X y.1) :=
    continuous_edgeField_level R (fun j => (hA.2.2.2 j).2.2.choose_spec.continuous) q x y.1
  have hI : Integrable (fun z => rowPotential R g z (X y.1 z)) ν :=
    (integrable_path_potential hL R hA g _ hX).restrict
  have hterm₂ : -C ≤ ∫ z, rowPotential R g z (X y.1 z) ∂ν := by
    have h₁ := integral_mono (integrable_const (-C)) hI
      (fun z => (row_potential_envelope hL R hA g z (X y.1 z)).1)
    rw [integral_const, smul_eq_mul] at h₁
    have h₂ := mul_le_of_le_one_left hC (restricted_free_mass D q)
    change ν.real univ * C ≤ C at h₂
    linarith
  have hExp : Real.exp (rowEnergy R g (X y.1 1) y.2) ≤ E y.1 := by
    unfold E
    rw [exp_rowAnnealedTail]
    simp only [sub_self, Finset.sum_const_zero, zero_div, Real.exp_zero, mul_one]
    have hsum := Finset.single_le_sum
      (f := fun σ => Real.exp (rowEnergy R g (X y.1 1) σ))
      (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ y.2)
    linarith
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (rowEnergy R g (X y.1 1) y.2 + 2*C) := by
      apply Real.exp_le_exp.mpr
      change rowEnergy R g (X y.1 1) y.2 - cdf D q * rowPotential R g q x -
        (∫ z, rowPotential R g z (X y.1 z) ∂ν) ≤ _
      linarith
    _ = Real.exp (2*C) * Real.exp (rowEnergy R g (X y.1 1) y.2) := by rw [add_comm, Real.exp_add]
    _ ≤ Real.exp (2*C) * E y.1 := mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le

private theorem exp_two_derivatives {L : ℝ → ℝ} (h : ContDiff ℝ 2 L) :
    deriv (fun t => Real.exp (L t)) = (fun t => Real.exp (L t) * deriv L t) ∧
    deriv (deriv (fun t => Real.exp (L t))) =
      (fun t => Real.exp (L t) * ((deriv L t)^2 + deriv (deriv L) t)) := by
  have h₁ (t : ℝ) := ((h.differentiable (by norm_num) t).hasDerivAt).exp
  have he : deriv (fun t => Real.exp (L t)) = (fun t => Real.exp (L t) * deriv L t) :=
    funext fun t => (h₁ t).deriv
  refine ⟨he, ?_⟩
  rw [he]
  funext t
  apply HasDerivAt.deriv
  convert (h₁ t).mul (h.differentiable_deriv_two t).hasDerivAt using 1
  ring

end SKUpper

open SKUpper

public theorem SKUpper.privateColumnDensityJet_of_rowLaws :
    SKUpper.RowLimitStatement → SKUpper.RowKernelStatement → SKUpper.PrivateColumnEndpointStatement →
    SKUpper.PrivateColumnDensityJetStatement := by
  intro hLimit _ _ D K tag hSection _ q _ g x i
  have hAd (t : ℝ) : AdmissibleRow (columnRow D (columnDirection i t)) :=
    (hLimit.2 D K tag hSection.2.1 hSection).2 _
  let L := fun (y : ColumnFuture D) t => columnFutureLogLikelihood D (columnDirection i t) g q x y
  let P := fun (y : ColumnFuture D × ColumnFuture D) t => L y.1 t + L y.2 t
  let density := columnPrivatePairDensity D i g q x
  let μ := (columnFutureReference D).prod (columnFutureReference D)
  let : IsFiniteMeasure (columnFutureReference D) := by
    unfold columnFutureReference
    infer_instance
  have hj (y : ColumnFuture D) := child_log_jet hLimit D i hAd g q x y
  have hP (y : ColumnFuture D × ColumnFuture D) : ContDiff ℝ 2 (P y) :=
    (hj y.1).1.add (hj y.2).1
  have hP₁ (y : ColumnFuture D × ColumnFuture D) (t : ℝ) :
      deriv (P y) t = deriv (L y.1) t + deriv (L y.2) t :=
    ((((hj y.1).1.differentiable (by norm_num) t).hasDerivAt).add
      ((hj y.2).1.differentiable (by norm_num) t).hasDerivAt).deriv
  have hP₂ (y : ColumnFuture D × ColumnFuture D) (t : ℝ) :
      deriv (deriv (P y)) t = deriv (deriv (L y.1)) t + deriv (deriv (L y.2)) t := by
    rw [funext (hP₁ y)]
    exact ((((hj y.1).1.differentiable_deriv_two t).hasDerivAt).add
      ((hj y.2).1.differentiable_deriv_two t).hasDerivAt).deriv
  have hb₁ (y : ColumnFuture D × ColumnFuture D) (t : ℝ) : |deriv (P y) t| ≤ 6 := by
    rw [hP₁]
    exact (abs_add_le _ _).trans (by linarith [(hj y.1).2.2.2.1 t, (hj y.2).2.2.2.1 t])
  have hb₂ (y : ColumnFuture D × ColumnFuture D) (t : ℝ) : |deriv (deriv (P y)) t| ≤ 8 := by
    rw [hP₂]
    exact (abs_add_le _ _).trans (by linarith [(hj y.1).2.2.2.2 t, (hj y.2).2.2.2.2 t])
  have hi := integrable_child_density hLimit D _ (hAd 0) g q x
  have hdensity : Integrable (density 0) μ := by
    change Integrable (fun y : ColumnFuture D × ColumnFuture D =>
      Real.exp (L y.1 0 + L y.2 0)) μ
    simp_rw [Real.exp_add]
    exact hi.mul_prod hi
  have hmL (t : ℝ) : Measurable (fun y => L y t) :=
    child_log_measurable hLimit D _ (hAd t) g q x
  have hm (t : ℝ) : Measurable (density t) :=
    (((hmL t).comp measurable_fst).add ((hmL t).comp measurable_snd)).exp
  have hc (y : ColumnFuture D × ColumnFuture D) : ContDiff ℝ 2 (fun t => density t y) :=
    (hP y).exp
  have hm₁ (t : ℝ) : Measurable (fun y => deriv (fun s => density s y) t) :=
    measurable_deriv_section (f' := fun u y => deriv (fun s => density s y) u)
      hm t fun y => ((hc y).differentiable (by norm_num) t).hasDerivAt
  have hm₂ (t : ℝ) : Measurable (fun y => deriv (deriv (fun s => density s y)) t) :=
    measurable_deriv_section (f' := fun u y => deriv (deriv (fun s => density s y)) u)
      hm₁ t fun y => ((hc y).differentiable_deriv_two t).hasDerivAt
  have hScore (y : ColumnFuture D) : deriv (L y) 0 = columnChildScore D i g q x y :=
    (hj y).2.1
  have hHessian (y : ColumnFuture D) :
      deriv (deriv (L y)) 0 = columnChildLogHessian D i g q x y := (hj y).2.2.1
  have hDensity₁ (y : ColumnFuture D × ColumnFuture D) (t : ℝ) :
      deriv (fun s => density s y) t = density t y * deriv (P y) t :=
    congrFun (exp_two_derivatives (hP y)).1 t
  have hDensity₂ (y : ColumnFuture D × ColumnFuture D) (t : ℝ) :
      deriv (deriv (fun s => density s y)) t =
        density t y * (deriv (P y) t ^ 2 + deriv (deriv (P y)) t) :=
    congrFun (exp_two_derivatives (hP y)).2 t
  let B := fun y => (51 * Real.exp 6) * density 0 y
  refine ⟨1, zero_lt_one, B, hdensity.const_mul _, fun t _ => ⟨hm t, hm₁ t, hm₂ t⟩,
    Eventually.of_forall fun y => ⟨(hc y).contDiffOn, ?_, ?_, ?_⟩⟩
  · change deriv (fun t => density t y) 0 = density 0 y * _
    simp only [hDensity₁, hP₁, hScore, columnChildPairScore]
  · change deriv (deriv (fun t => density t y)) 0 = density 0 y * _
    simp only [hDensity₂, hP₁, hP₂, hScore, hHessian, columnChildPairRelativeHessian,
      columnChildPairScore, add_assoc]
  · intro t ht
    change |density t y| + |deriv (fun s => density s y) t| +
      |deriv (deriv (fun s => density s y)) t| ≤ B y
    rw [hDensity₂, hDensity₁]
    have hpos : 0 ≤ density t y := (Real.exp_pos _).le
    have hSq : |deriv (P y) t ^ 2| ≤ 36 := by
      rw [abs_pow]
      calc
        _ ≤ (6 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb₁ y t) 2
        _ = 36 := by norm_num
    have hDd : |deriv (P y) t ^ 2 + deriv (deriv (P y)) t| ≤ 44 :=
      (abs_add_le _ _).trans (by linarith [hSq, hb₂ y t])
    have hLip := lipschitz_of_abs_deriv (C := 6) ((hP y).differentiable (by norm_num)) (hb₁ y)
    have hdist := hLip.dist_le_mul t 0
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hDiff : P y t - P y 0 ≤ 6 := by
      simp only [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans (hdist.trans (by norm_num; linarith))
    have hGrowth : density t y ≤ Real.exp 6 * density 0 y := by
      change Real.exp (P y t) ≤ Real.exp 6 * Real.exp (P y 0)
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    change |density t y| + |density t y * deriv (P y) t| +
      |density t y * (deriv (P y) t ^ 2 + deriv (deriv (P y)) t)| ≤ B y
    simp only [abs_mul, abs_of_nonneg hpos]
    calc
      _ ≤ density t y + density t y * 6 + density t y * 44 :=
        add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (hb₁ y t) hpos) _)
          (mul_le_mul_of_nonneg_left hDd hpos)
      _ = 51 * density t y := by ring
      _ ≤ B y := by
        dsimp [B]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hGrowth (by norm_num)
