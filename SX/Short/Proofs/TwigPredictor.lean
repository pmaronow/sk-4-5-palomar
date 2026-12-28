module
public import SX.Short.Statements.TwigCore
public import ULongConeMoments
public import UPhysicalShellTails
public import UClippedPhysical
public import UWindowScale
public import URankRetained
public import UTrimmedCells
public import UEarlyLongRows
public import UWindowLocal
public import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main
import all LowBands
import Batteries.Tactic.OpenPrivate

open private bandMass from LowBands

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory

private noncomputable def twKc (f : SKSharp.Twig.Fixed) : ℝ :=
  (SKSharp.UpperFlank.momentConstant f.top f.C * ((8:ℕ):ℝ)^7)^8

private noncomputable def twC (f : SKSharp.Twig.Fixed) (C : ℝ) : ℝ :=
  2*f.β^2 + 2*twKc f*f.β^2 + 5*C

private theorem twKc_nonneg (f : SKSharp.Twig.Fixed) : 0 ≤ twKc f := by
  unfold twKc
  positivity

private theorem twC_one (f : SKSharp.Twig.Fixed) (C : ℝ) (hC : 1 ≤ C) : 1 ≤ twC f C := by
  unfold twC
  have h1 := mul_nonneg (twKc_nonneg f) (sq_nonneg f.β)
  nlinarith [sq_nonneg f.β]

private theorem tw_tele (y0 : ℝ) (hy0 : 0 ≤ y0) (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (if y0 < x then x^3 else 0) ≤
      (∑ k ∈ Finset.range n,
        if y0*2^k < x ∧ x ≤ 2*(y0*2^k) then 2*(y0*2^k)*x^2 else 0) +
      (if y0*2^n < x then x^3 else 0) := by
  have hx3 : 0 ≤ x^3 := pow_nonneg hx 3
  induction n with
  | zero => simp
  | succ n ih =>
    have e : y0*2^(n+1) = 2*(y0*2^n) := by ring
    have hp : 0 ≤ y0*2^n := mul_nonneg hy0 (by positivity)
    have step : (if y0*2^n < x then x^3 else 0) ≤
        (if y0*2^n < x ∧ x ≤ 2*(y0*2^n) then 2*(y0*2^n)*x^2 else 0) +
        (if y0*2^(n+1) < x then x^3 else 0) := by
      rw [e]
      by_cases h1 : y0*2^n < x
      · by_cases h2 : x ≤ 2*(y0*2^n)
        · have h3 : ¬ (2*(y0*2^n) < x) := not_lt.2 h2
          simp only [h1, h2, h3, and_self, ↓reduceIte, add_zero]
          nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h2)]
        · have h3 : 2*(y0*2^n) < x := lt_of_not_ge h2
          simp only [h1, h2, h3, and_false, ↓reduceIte, zero_add]
          try nlinarith [sq_nonneg x]
      · simp only [h1, ↓reduceIte]
        split_ifs <;> nlinarith [sq_nonneg x, pow_nonneg hx 3, mul_nonneg hp (sq_nonneg x),
          mul_nonneg hx (sq_nonneg x)]
    rw [Finset.sum_range_succ]
    linarith [ih, step]

private theorem tw_pointwise (y0 Wa : ℝ) (n : ℕ) (hy0 : 0 < y0) (hWa : 0 < Wa)
    (hn : Wa ≤ y0*2^n) (B : ℝ) :
    |B|^3 ≤ y0^3 + (∑ k ∈ Finset.range n,
        if y0*2^k < |B| ∧ |B| ≤ 2*(y0*2^k) then 2*(y0*2^k)*B^2 else 0) + |B|^8/Wa^5 := by
  have hx : 0 ≤ |B| := abs_nonneg B
  have ht := tw_tele y0 hy0.le |B| hx n
  simp only [sq_abs] at ht
  have hI : (if y0*2^n < |B| then |B|^3 else 0) ≤ |B|^8/Wa^5 := by
    split_ifs with h
    · have hWx : Wa < |B| := lt_of_le_of_lt hn h
      rw [le_div_iff₀ (pow_pos hWa 5)]
      have h5 : Wa^5 ≤ |B|^5 := pow_le_pow_left₀ hWa.le hWx.le 5
      calc |B|^3 * Wa^5 ≤ |B|^3 * |B|^5 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hx 3)
        _ = |B|^8 := by ring
    · exact div_nonneg (pow_nonneg hx 8) (pow_nonneg hWa.le 5)
  have hC0 : |B|^3 ≤ y0^3 + (if y0 < |B| then |B|^3 else 0) := by
    split_ifs with h
    · nlinarith [pow_nonneg hy0.le 3]
    · have h' : |B| ≤ y0 := not_lt.1 h
      have := pow_le_pow_left₀ hx h' 3
      nlinarith [pow_nonneg hy0.le 3]
  linarith [ht, hI, hC0]

private theorem tw_cube (A v : ℝ) (hA : 0 < A) (hv : 0 < v) :
    ((A*v)^(-(1/3:ℝ)))^3 = (A*v)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hA hv).le]
  rw [show (-(1/3:ℝ)) * ((3:ℕ):ℝ) = -1 by norm_num]
  exact Real.rpow_neg_one _

private theorem tw_t_ge (A v : ℝ) (hA : 1 ≤ A) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    1/A ≤ (A*v)^(-(1/3:ℝ)) := by
  have hA0 : 0 < A := by linarith
  have hAv : 0 < A*v := mul_pos hA0 hv0
  have hcube := tw_cube A v hA0 hv0
  have ht0 : 0 ≤ (A*v)^(-(1/3:ℝ)) := Real.rpow_nonneg hAv.le _
  have hle : (1/A)^3 ≤ ((A*v)^(-(1/3:ℝ)))^3 := by
    rw [hcube, ← one_div]
    have h1 : 1/A ≤ 1/(A*v) := one_div_le_one_div_of_le hAv (by nlinarith)
    have h2 : (1/A)^3 ≤ 1/A :=
      pow_le_of_le_one (one_div_pos.2 hA0).le ((div_le_one hA0).2 hA) (by norm_num)
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) ht0 hle

private theorem tw_count (y0 Wa A : ℝ) (n : ℕ) (hy0 : 0 < y0) (hA : 1 ≤ A)
    (hWa : Wa ≤ A^3*y0) (hn : Wa ≤ y0*2^n) (hmin : ∀ m < n, y0*2^m < Wa) :
    (n:ℝ) ≤ 5*(1 + Real.log A) := by
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have h1 : y0*2^m < Wa := hmin m (by omega)
    have h3 : y0*2^m < y0*A^3 := by linarith [mul_comm y0 (A^3)]
    have h2 : (2:ℝ)^m < A^3 := lt_of_mul_lt_mul_left h3 hy0.le
    have h5 : Real.log ((2:ℝ)^m) < Real.log (A^3) := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow, Real.log_pow] at h5
    have h6 := Real.log_two_gt_d9
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have h7 := mul_le_mul_of_nonneg_left h6.le hm0
    push_cast at h5 ⊢
    linarith

private theorem tw_split {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (c : ℝ) (n : ℕ) (f : ℕ → α → ℝ) (g : α → ℝ) (hf : ∀ k, Integrable (f k) μ)
    (hg : Integrable g μ) :
    ∫ z, (c + ∑ k ∈ Finset.range n, f k z) + g z ∂μ
      = c + ∑ k ∈ Finset.range n, ∫ z, f k z ∂μ + ∫ z, g z ∂μ := by
  have hs : Integrable (fun z => ∑ k ∈ Finset.range n, f k z) μ :=
    integrable_finsetSum _ fun k _ => hf k
  have h1 : Integrable (fun z => c + ∑ k ∈ Finset.range n, f k z) μ :=
    (integrable_const c).add hs
  have e1 : ∫ z, (c + ∑ k ∈ Finset.range n, f k z) + g z ∂μ
      = ∫ z, (c + ∑ k ∈ Finset.range n, f k z) ∂μ + ∫ z, g z ∂μ := integral_add h1 hg
  have e2 : ∫ z, (c + ∑ k ∈ Finset.range n, f k z) ∂μ
      = ∫ _z, c ∂μ + ∫ z, ∑ k ∈ Finset.range n, f k z ∂μ :=
    integral_add (integrable_const c) hs
  have e3 : ∫ z, ∑ k ∈ Finset.range n, f k z ∂μ = ∑ k ∈ Finset.range n, ∫ z, f k z ∂μ :=
    integral_finsetSum _ fun k _ => hf k
  have e4 : ∫ _z, c ∂μ = c := by simp
  rw [e1, e2, e3, e4]

private theorem tw_ae_transfer {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {η ν : Measure α} (h : η ≤ ν) (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂η, p x := by
  rw [ae_iff] at hp ⊢
  exact le_antisymm ((Measure.le_iff'.1 h _).trans hp.le) zero_le

private theorem tw_mom01 (D : SKUpper.Trial) (q : SKUpper.Level) (k : ℕ) :
    0 ≤ ∫ z, |SKUpper.centeredSelf D q z|^k ∂SKUpper.physicalLaw D ∧
    ∫ z, |SKUpper.centeredSelf D q z|^k ∂SKUpper.physicalLaw D ≤ 1 := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  constructor
  · exact integral_nonneg fun z => by positivity
  · calc ∫ z, |SKUpper.centeredSelf D q z|^k ∂SKUpper.physicalLaw D
        ≤ ∫ _z, (1:ℝ) ∂SKUpper.physicalLaw D :=
          integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) (integrable_const 1)
            (ae_of_all _ fun z => pow_le_one₀ (abs_nonneg _)
              (SKSharp.actualCenteredSelf_abs_le D q z))
      _ = 1 := by simp

private theorem tw_meas (D : SKUpper.Trial) (k : ℕ) :
    Measurable (fun q : SKUpper.Level =>
      ∫ z, |SKUpper.centeredSelf D q z|^k ∂SKUpper.physicalLaw D) := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hf : Measurable (fun p : SKUpper.Level × SKUpper.Sample D =>
      |SKUpper.centeredSelf D p.1 p.2|^k) :=
    ((SKSharp.actualCenteredSelf_joint D).abs).pow_const k
  exact (hf.stronglyMeasurable.integral_prod_right (ν := SKUpper.physicalLaw D)).measurable

private noncomputable def twIte (D : SKUpper.Trial) (q : SKUpper.Level) (y : ℝ)
    (z : SKUpper.Sample D) : ℝ :=
  if y < |SKUpper.centeredSelf D q z| ∧ |SKUpper.centeredSelf D q z| ≤ 2*y
    then 2*y*SKUpper.centeredSelf D q z^2 else 0

private theorem tw_shell_eq (D : SKUpper.Trial) (q : SKUpper.Level) (y : ℝ) :
    ∫ z, twIte D q y z ∂SKUpper.physicalLaw D = 2*y*SKSharp.physicalSquareShellAt D y q := by
  unfold twIte SKSharp.physicalSquareShellAt
  rw [← integral_const_mul]
  congr 1
  ext z
  split_ifs <;> simp

private theorem tw_B_meas (D : SKUpper.Trial) (q : SKUpper.Level) :
    Measurable (fun z : SKUpper.Sample D => SKUpper.centeredSelf D q z) := by
  have hself : Measurable (SKUpper.selfOverlap D q) :=
    QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (SKUpper.oldTime D)
      (SKUpper.oldTimeBound D) q
  exact hself.sub_const (SKUpper.expectedSelfOverlap D q)

private theorem tw_pow_int (D : SKUpper.Trial) (q : SKUpper.Level) (k : ℕ) :
    Integrable (fun z => |SKUpper.centeredSelf D q z|^k) (SKUpper.physicalLaw D) := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hB := tw_B_meas D q
  refine Integrable.of_bound ((hB.abs).pow_const k).aestronglyMeasurable 1
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (abs_nonneg _) (SKSharp.actualCenteredSelf_abs_le D q z)

private theorem tw_ite_int (D : SKUpper.Trial) (q : SKUpper.Level) (y : ℝ) (hy : 0 ≤ y) :
    Integrable (twIte D q y) (SKUpper.physicalLaw D) := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hB := tw_B_meas D q
  have hm : Measurable (twIte D q y) := by
    unfold twIte
    refine Measurable.ite ?_ (measurable_const.mul (hB.pow_const 2)) measurable_const
    exact (measurableSet_lt measurable_const hB.abs).inter
      (measurableSet_le hB.abs measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable (2*y) (ae_of_all _ fun z => ?_)
  have hBle := SKSharp.actualCenteredSelf_abs_le D q z
  unfold twIte
  split_ifs with h
  · have hB2 : SKUpper.centeredSelf D q z^2 ≤ 1 := by
      nlinarith [sq_abs (SKUpper.centeredSelf D q z), abs_nonneg (SKUpper.centeredSelf D q z)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hy) (sq_nonneg _))]
    nlinarith [mul_le_mul_of_nonneg_left hB2 (by linarith : (0:ℝ) ≤ 2*y)]
  · rw [Real.norm_eq_abs, abs_zero]
    linarith

private theorem tw_eight (D : SKUpper.Trial) (hρ : 0 < D.ρ) (q : SKUpper.Level) {W K : ℝ}
    (hW : 0 < W) (hK : SKSharp.Path.replicaMoment D q W 8 ≤ K) :
    ∫ z, |SKUpper.centeredSelf D q z|^8 ∂SKUpper.physicalLaw D ≤ W^8 * K := by
  have hW0 : W ≠ 0 := hW.ne'
  have hc := SKSharp.UpperFlank.centeredSelf_moment_le_replica D hρ q hW 8
  have e : ∫ z, |SKUpper.centeredSelf D q z|^8 ∂SKUpper.physicalLaw D
      = W^8 * ∫ z, |SKUpper.centeredSelf D q z/W|^8 ∂SKUpper.physicalLaw D := by
    rw [← integral_const_mul]
    congr 1
    ext z
    rw [abs_div, abs_of_pos hW, div_pow]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (hc.trans hK) (by positivity)

private theorem tw_bound_q (D : SKUpper.Trial) (y0 Wa : ℝ) (n : ℕ) (hy0 : 0 < y0)
    (hWa : 0 < Wa) (hn : Wa ≤ y0*2^n) (q : SKUpper.Level) :
    ∫ z, |SKUpper.centeredSelf D q z|^3 ∂SKUpper.physicalLaw D ≤
      y0^3 + (∑ k ∈ Finset.range n, 2*(y0*2^k)*SKSharp.physicalSquareShellAt D (y0*2^k) q)
        + (∫ z, |SKUpper.centeredSelf D q z|^8 ∂SKUpper.physicalLaw D)/Wa^5 := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hsplit := tw_split (SKUpper.physicalLaw D) (y0^3) n
    (fun k z => twIte D q (y0*2^k) z) (fun z => |SKUpper.centeredSelf D q z|^8/Wa^5)
    (fun k => tw_ite_int D q (y0*2^k) (mul_nonneg hy0.le (by positivity)))
    ((tw_pow_int D q 8).div_const _)
  calc ∫ z, |SKUpper.centeredSelf D q z|^3 ∂SKUpper.physicalLaw D
      ≤ ∫ z, (y0^3 + (∑ k ∈ Finset.range n, twIte D q (y0*2^k) z))
          + |SKUpper.centeredSelf D q z|^8/Wa^5 ∂SKUpper.physicalLaw D := by
        refine integral_mono (tw_pow_int D q 3) ?_ (fun z => tw_pointwise y0 Wa n hy0 hWa hn _)
        exact (((integrable_const _).add (integrable_finsetSum _ fun k _ =>
          tw_ite_int D q (y0*2^k) (mul_nonneg hy0.le (by positivity)))).add
          ((tw_pow_int D q 8).div_const _))
    _ = y0^3 + (∑ k ∈ Finset.range n, ∫ z, twIte D q (y0*2^k) z ∂SKUpper.physicalLaw D)
          + ∫ z, |SKUpper.centeredSelf D q z|^8/Wa^5 ∂SKUpper.physicalLaw D := hsplit
    _ = y0^3 + (∑ k ∈ Finset.range n, 2*(y0*2^k)*SKSharp.physicalSquareShellAt D (y0*2^k) q)
          + (∫ z, |SKUpper.centeredSelf D q z|^8 ∂SKUpper.physicalLaw D)/Wa^5 := by
        rw [integral_div, Finset.sum_congr rfl (fun k _ => tw_shell_eq D q (y0*2^k))]

private theorem tw_band (f : SKSharp.Twig.Fixed) (C : ℝ) (hC : 1 ≤ C)
    (b : SKSharp.Twig.Band f) (hT : SKSharp.Twig.Trim b) (hS : SKSharp.Twig.Shell b C)
    (η : Measure SKUpper.Level) (hη : η ≤ b.η) :
    SKSharp.Twig.Pay η (fun q => ∫ ω, |SKUpper.centeredSelf b.D q ω|^3 ∂SKUpper.physicalLaw b.D)
      (twC f C * b.L^2 / b.M) := by
  have := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob b.D
  have hNb : b.D.N = b.n := b.node.1
  have hβb : b.D.β = f.β := b.node.2.1
  have hρb : b.D.ρ = b.ρ := b.node.2.2.1
  have hNpos : 0 < b.D.N := b.D.positiveSize
  have hρpos : 0 < b.D.ρ := b.ht.1
  have hsp : 0 < SKUpper.hardStart b.D.N := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _) 2
  have hA1 : 1 ≤ b.A := by
    show 1 ≤ b.D.ρ / SKUpper.hardStart b.D.N
    rw [le_div_iff₀ hsp, one_mul, hNb, hρb]
    exact b.hρ
  have hA0 : 0 < b.A := by linarith
  have hr : 0 < b.r := SKSharp.radius_pos hNpos
  have hβpos : 0 < f.β := by linarith [f.β₁]
  have hs : 0 < b.D.s := b.D.floorRange.1
  have hvpos : 0 < b.v := mul_pos (pow_pos two_pos _) hs
  have hv1 : b.v ≤ 1 := b.cap
  have hWpos : 0 < b.W := mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hW_le : b.W ≤ b.r * b.A := by
    show b.r * b.A^(89/100:ℝ) ≤ b.r * b.A
    have hA89 : b.A^(89/100:ℝ) ≤ b.A := by
      calc b.A^(89/100:ℝ) ≤ b.A^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
        _ = b.A := Real.rpow_one _
    exact mul_le_mul_of_nonneg_left hA89 hr.le
  have hMform : b.M = b.D.β^2 * b.A / b.r^3 :=
    SKSharp.UpperFlank.physical_clockMass hNpos rfl
  have hMform' : b.M = f.β^2 * b.A / b.r^3 := by rw [hMform, hβb]
  have hMpos : 0 < b.M := by
    rw [hMform']
    exact div_pos (mul_pos (pow_pos hβpos 2) hA0) (pow_pos hr 3)
  have hL1 : 1 ≤ b.L := by
    show 1 ≤ 1 + Real.log b.A
    linarith [Real.log_nonneg hA1]

  have := SKUpper.freeMeasure b.D
  have hfree : IsFiniteMeasure (SKUpper.freeMeasure b.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have hbη : b.η ≤ (SKUpper.freeMeasure b.D).restrict (SKUpper.cdfBand b.D b.h) := by
    show SKSharp.UpperFlank.earlyLongOriginal b.O b.D f.top b.h f.K.far b.U ≤ _
    unfold SKSharp.UpperFlank.earlyLongOriginal SKSharp.UpperFlank.coarseRetainedBand
      SKSharp.UpperFlank.trimmedMeasure
    exact Measure.restrict_le_self.trans (Measure.restrict_le_self.trans
      (Measure.restrict_le_self.trans (SKSharp.UpperFlank.baseBand_le _ _ _ _ _).2))
  have hηle : η ≤ (SKUpper.freeMeasure b.D).restrict (SKUpper.cdfBand b.D b.h) :=
    hη.trans hbη
  have hηfin : IsFiniteMeasure η := isFiniteMeasure_of_le _ hηle
  have hmass : η.real Set.univ ≤ 2 * b.v := by
    have h1 : η.real Set.univ ≤ ((SKUpper.freeMeasure b.D).restrict
        (SKUpper.cdfBand b.D b.h)).real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 hηle _)
    exact h1.trans (bandMass b.D b.h)
  have hk8 : ∀ᵐ q ∂η, SKSharp.Path.replicaMoment b.D q b.W 8 ≤ twKc f := by
    have hT' : ∀ᵐ q ∂b.η, SKSharp.Path.replicaMoment b.D q b.W 8 ≤ twKc f := by
      unfold SKSharp.Twig.Trim at hT
      filter_upwards [hT] with q hq
      exact hq 8 (by norm_num) (by omega)
    exact tw_ae_transfer hη hT'

  set y0 : ℝ := b.r*(b.A*b.v)^(-(1/3:ℝ)) with hy0def
  set Wa : ℝ := b.W*b.A with hWadef
  have hy0 : 0 < y0 := mul_pos hr (Real.rpow_pos_of_pos (mul_pos hA0 hvpos) _)
  have hWa : 0 < Wa := mul_pos hWpos hA0
  have hWA_ratio : Wa ≤ b.A^3 * y0 := by
    have ht := tw_t_ge b.A b.v hA1 hvpos hv1
    have h3 : b.A^3 * (b.r * (1/b.A)) = b.r * b.A^2 := by
      have hA' : b.A ≠ 0 := hA0.ne'
      field_simp
    have h4 : b.A^3 * (b.r * (1/b.A)) ≤ b.A^3 * (b.r * (b.A*b.v)^(-(1/3:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hr.le) (pow_nonneg hA0.le 3)
    have h5 : Wa ≤ b.r * b.A^2 := by
      have := mul_le_mul_of_nonneg_right hW_le hA0.le
      rw [hWadef]
      nlinarith
    rw [hy0def]
    linarith
  have hex : ∃ k : ℕ, Wa ≤ y0*2^k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Wa/y0) (by norm_num : (1:ℝ) < 2)
    exact ⟨k, by have := (div_lt_iff₀ hy0).1 hk; linarith⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, Wa ≤ y0*2^n ∧ ∀ m < n, y0*2^m < Wa :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_le.1 (Nat.find_min hex hm)⟩
  have hcount : (n:ℝ) ≤ 5*b.L := tw_count y0 Wa b.A n hy0 hA1 hWA_ratio hn hmin
  have hmemS : ∀ k ∈ Finset.range n, y0*2^k ∈ Icc y0 Wa := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨le_mul_of_one_le_right hy0.le (one_le_pow₀ (by norm_num)), (hmin k hk).le⟩

  have hShell : ∀ k ∈ Finset.range n,
      Integrable (fun q => 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q) η ∧
      ∫ q, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η ≤ C*b.L/b.M := by
    intro k hk
    obtain ⟨h1, h2⟩ := hS η hη (y0*2^k) (hmemS k hk)
    refine ⟨h1, ?_⟩
    have h3 : ∫ q, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η
        ≤ ∫ q, |2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q| ∂η :=
      integral_mono h1 h1.abs (fun q => le_abs_self _)
    exact h3.trans h2
  have hShellSum : ∑ k ∈ Finset.range n,
      ∫ q, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η
      ≤ (n:ℝ) * (C*b.L/b.M) := by
    calc ∑ k ∈ Finset.range n, ∫ q, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η
        ≤ ∑ k ∈ Finset.range n, (C*b.L/b.M) := Finset.sum_le_sum fun k hk => (hShell k hk).2
      _ = (n:ℝ) * (C*b.L/b.M) := by simp [Finset.sum_const, Finset.card_range]
  have hShI : ∀ k ∈ Finset.range n,
      Integrable (fun q => 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q) η :=
    fun k hk => (hShell k hk).1

  have hGm := tw_meas b.D 3
  have hQm := (tw_meas b.D 8).div_const (Wa^5)
  have hGint : Integrable (fun q => ∫ z, |SKUpper.centeredSelf b.D q z|^3
      ∂SKUpper.physicalLaw b.D) η := by
    refine Integrable.of_bound hGm.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
    obtain ⟨h0, h1⟩ := tw_mom01 b.D q 3
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hQint : Integrable (fun q => (∫ z, |SKUpper.centeredSelf b.D q z|^8
      ∂SKUpper.physicalLaw b.D)/Wa^5) η := by
    refine Integrable.of_bound hQm.aestronglyMeasurable (1/Wa^5) (ae_of_all _ fun q => ?_)
    obtain ⟨h0, h1⟩ := tw_mom01 b.D q 8
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (pow_nonneg hWa.le 5))]
    exact div_le_div_of_nonneg_right h1 (pow_nonneg hWa.le 5)
  have hRint : Integrable (fun q => y0^3 + (∑ k ∈ Finset.range n,
      2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q)
      + (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5) η :=
    ((integrable_const _).add (integrable_finsetSum _ hShI)).add hQint
  have hpt : ∀ q, (∫ z, |SKUpper.centeredSelf b.D q z|^3 ∂SKUpper.physicalLaw b.D)
      ≤ y0^3 + (∑ k ∈ Finset.range n, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q)
      + (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5 :=
    fun q => tw_bound_q b.D y0 Wa n hy0 hWa hn q
  have hGle := integral_mono hGint hRint hpt
  have hRsplit : ∫ q, (y0^3 + (∑ k ∈ Finset.range n,
      2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q)
      + (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5) ∂η
      = y0^3 * η.real Set.univ + (∑ k ∈ Finset.range n,
        ∫ q, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η)
        + ∫ q, (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5 ∂η := by
    have hc1 : Integrable (fun q => y0^3 + ∑ k ∈ Finset.range n,
        2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q) η :=
      (integrable_const _).add (integrable_finsetSum _ hShI)
    have e1 : ∫ q, (y0^3 + (∑ k ∈ Finset.range n,
        2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q)
        + (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5) ∂η
        = ∫ q, (y0^3 + ∑ k ∈ Finset.range n,
          2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q) ∂η
          + ∫ q, (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5 ∂η :=
      integral_add hc1 hQint
    have e2 : ∫ q, (y0^3 + ∑ k ∈ Finset.range n,
        2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q) ∂η
        = ∫ _q, y0^3 ∂η + ∫ q, ∑ k ∈ Finset.range n,
          2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η :=
      integral_add (integrable_const _) (integrable_finsetSum _ hShI)
    have e3 : ∫ q, ∑ k ∈ Finset.range n,
        2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η
        = ∑ k ∈ Finset.range n, ∫ q, 2*(y0*2^k)*SKSharp.physicalSquareShellAt b.D (y0*2^k) q ∂η :=
      integral_finsetSum _ hShI
    have e4 : ∫ _q, y0^3 ∂η = y0^3 * η.real Set.univ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [e1, e2, e3, e4]
  have hQle : ∫ q, (∫ z, |SKUpper.centeredSelf b.D q z|^8 ∂SKUpper.physicalLaw b.D)/Wa^5 ∂η
      ≤ η.real Set.univ * (b.W^8 * twKc f / Wa^5) := by
    have hconst : ∫ _q, (b.W^8 * twKc f / Wa^5) ∂η
        = η.real Set.univ * (b.W^8 * twKc f / Wa^5) := by
      rw [integral_const, smul_eq_mul]
    rw [← hconst]
    refine integral_mono_ae hQint (integrable_const _) ?_
    filter_upwards [hk8] with q hq
    exact div_le_div_of_nonneg_right (tw_eight b.D hρpos q hWpos hq) (pow_nonneg hWa.le 5)
  have hQc : η.real Set.univ * (b.W^8 * twKc f / Wa^5) ≤ 2 * (twKc f * (b.r^3/b.A)) := by
    have hK := twKc_nonneg f
    have hQ0 : 0 ≤ b.W^8 * twKc f / Wa^5 :=
      div_nonneg (mul_nonneg (pow_nonneg hWpos.le 8) hK) (pow_nonneg hWa.le 5)
    have hWne : b.W ≠ 0 := hWpos.ne'
    have hAne : b.A ≠ 0 := hA0.ne'
    have hW8 : b.W^8 / Wa^5 = b.W^3 / b.A^5 := by
      rw [hWadef]
      field_simp
    have hW3 : b.W^3 ≤ (b.r*b.A)^3 := pow_le_pow_left₀ hWpos.le hW_le 3
    have hR : b.W^3/b.A^5 ≤ b.r^3/b.A := by
      calc b.W^3/b.A^5 ≤ (b.r*b.A)^3/b.A^5 := div_le_div_of_nonneg_right hW3 (pow_nonneg hA0.le 5)
        _ = b.r^3/b.A^2 := by
          field_simp
        _ ≤ b.r^3/b.A := div_le_div_of_nonneg_left (pow_nonneg hr.le 3) hA0 (by nlinarith)
    have hQle' : b.W^8 * twKc f / Wa^5 ≤ twKc f * (b.r^3/b.A) := by
      calc b.W^8 * twKc f / Wa^5 = twKc f * (b.W^8/Wa^5) := by ring
        _ = twKc f * (b.W^3/b.A^5) := by rw [hW8]
        _ ≤ twKc f * (b.r^3/b.A) := mul_le_mul_of_nonneg_left hR hK
    have hm2 : η.real Set.univ ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_right hm2 hQ0
    linarith

  have hyv : y0^3 * b.v = b.r^3/b.A := by
    have hvne : b.v ≠ 0 := hvpos.ne'
    have hAne : b.A ≠ 0 := hA0.ne'
    rw [hy0def, mul_pow, tw_cube b.A b.v hA0 hvpos]
    field_simp
  have hX : b.r^3/b.A = f.β^2/b.M := by
    rw [hMform']
    have hAne : b.A ≠ 0 := hA0.ne'
    have hrne : b.r ≠ 0 := hr.ne'
    have hβne : f.β ≠ 0 := hβpos.ne'
    field_simp
  have I1 : y0^3 * η.real Set.univ ≤ 2 * (f.β^2/b.M) := by
    rw [← hX]
    calc y0^3 * η.real Set.univ ≤ y0^3 * (2*b.v) :=
          mul_le_mul_of_nonneg_left hmass (pow_nonneg hy0.le 3)
      _ = 2*(y0^3*b.v) := by ring
      _ = 2*(b.r^3/b.A) := by rw [hyv]
  have hnonneg : 0 ≤ C*b.L/b.M :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hMpos.le
  have I2 : (n:ℝ) * (C*b.L/b.M) ≤ 5*C*(b.L^2/b.M) := by
    calc (n:ℝ) * (C*b.L/b.M) ≤ (5*b.L) * (C*b.L/b.M) :=
          mul_le_mul_of_nonneg_right hcount hnonneg
      _ = 5*C*(b.L^2/b.M) := by ring
  have hXT : f.β^2/b.M ≤ f.β^2*(b.L^2/b.M) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hL1)) hMpos.le
  have hKXT : twKc f * (f.β^2/b.M) ≤ twKc f * (f.β^2*(b.L^2/b.M)) :=
    mul_le_mul_of_nonneg_left hXT (twKc_nonneg f)
  have hexp : twC f C * b.L^2 / b.M
      = 2*(f.β^2*(b.L^2/b.M)) + 2*(twKc f*(f.β^2*(b.L^2/b.M))) + 5*C*(b.L^2/b.M) := by
    unfold twC
    ring
  rw [hX] at hQc

  refine ⟨hGint, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  have habs : ∫ q, |∫ z, |SKUpper.centeredSelf b.D q z|^3 ∂SKUpper.physicalLaw b.D| ∂η
      = ∫ q, ∫ z, |SKUpper.centeredSelf b.D q z|^3 ∂SKUpper.physicalLaw b.D ∂η :=
    integral_congr_ae (ae_of_all _ fun q =>
      abs_of_nonneg (integral_nonneg fun z => by positivity))
  rw [habs]
  linarith [hGle, hRsplit, hQle, hQc, I1, hShellSum, I2, hKXT, hXT, hexp]

public theorem TwigPredictor : SKSharp.Twig.PredictorStatement := by
  intro f C hC
  refine ⟨twC f C, twC_one f C hC, ?_⟩
  exact Filter.Eventually.of_forall fun _n b _ hT hS η hη => tw_band f C hC b hT hS η hη

end SKSharp.Short.Proofs
