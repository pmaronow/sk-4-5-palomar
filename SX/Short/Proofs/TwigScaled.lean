module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open MeasureTheory
open SKUpper
open SKSharp.Path

private theorem sq_half_rpow {A : ℝ} (hA : 0 < A) :
    (A ^ (1/10:ℝ)) ^ 2 = A ^ (2/10:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
  norm_num

private theorem log_sq_le {A : ℝ} (hA : 1 ≤ A) :
    (1 + Real.log A) ^ 2 ≤ 121 * A ^ (2/10:ℝ) := by
  have hA0 : 0 < A := by linarith
  have h1 : Real.log A ≤ A ^ (1/10:ℝ) / (1/10) := Real.log_le_rpow_div hA0.le (by norm_num)
  have hu : 1 ≤ A ^ (1/10:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hlog : 0 ≤ Real.log A := Real.log_nonneg hA
  have h2 : Real.log A ≤ 10 * A ^ (1/10:ℝ) := by
    have e : A ^ (1/10:ℝ) / (1/10) = 10 * A ^ (1/10:ℝ) := by ring
    linarith
  have hL : 1 + Real.log A ≤ 11 * A ^ (1/10:ℝ) := by linarith
  have hL0 : 0 ≤ 1 + Real.log A := by linarith
  have hsq := sq_half_rpow hA0
  have h3 := mul_le_mul hL hL hL0 (by linarith : (0:ℝ) ≤ 11 * A ^ (1/10:ℝ))
  calc (1 + Real.log A) ^ 2 = (1 + Real.log A) * (1 + Real.log A) := by ring
    _ ≤ (11 * A ^ (1/10:ℝ)) * (11 * A ^ (1/10:ℝ)) := h3
    _ = 121 * A ^ (2/10:ℝ) := by rw [← hsq]; ring

private theorem absorb_A {A : ℝ} (hA : 1 ≤ A) :
    A ^ (52/100:ℝ) * (1 + Real.log A) ^ 2 / A ≤ 121 * A ^ (-(1/10):ℝ) := by
  have hA0 : 0 < A := by linarith
  have h1 : A ^ ((52/100:ℝ) - 1) = A ^ (52/100:ℝ) / A := Real.rpow_sub_one hA0.ne' _
  have hpos : 0 < A ^ ((52/100:ℝ) - 1) := Real.rpow_pos_of_pos hA0 _
  have h3 : A ^ ((52/100:ℝ) - 1) * (1 + Real.log A) ^ 2
      ≤ A ^ ((52/100:ℝ) - 1) * (121 * A ^ (2/10:ℝ)) :=
    mul_le_mul_of_nonneg_left (log_sq_le hA) hpos.le
  have h4 : A ^ ((52/100:ℝ) - 1) * (121 * A ^ (2/10:ℝ)) = 121 * A ^ (-(28/100):ℝ) := by
    rw [mul_left_comm, ← Real.rpow_add hA0]
    norm_num
  have h5 : A ^ (-(28/100):ℝ) ≤ A ^ (-(1/10):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h6 : A ^ (52/100:ℝ) * (1 + Real.log A) ^ 2 / A
      = A ^ ((52/100:ℝ) - 1) * (1 + Real.log A) ^ 2 := by
    rw [h1]; ring
  rw [h6]
  linarith

private theorem absorb_W {A r : ℝ} (hA : 1 ≤ A) :
    A ^ (52/100:ℝ) * (r * A ^ (89/100:ℝ)) ^ 2 ≤ A ^ 4 * r ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hB : (A ^ (89/100:ℝ)) ^ 2 = A ^ (178/100:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    norm_num
  have hC : A ^ (52/100:ℝ) * A ^ (178/100:ℝ) = A ^ (230/100:ℝ) := by
    rw [← Real.rpow_add hA0]
    norm_num
  have hD : A ^ (230/100:ℝ) ≤ A ^ (4:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hE : A ^ (4:ℝ) = A ^ 4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have eq : A ^ (52/100:ℝ) * (r * A ^ (89/100:ℝ)) ^ 2
      = r ^ 2 * (A ^ (52/100:ℝ) * A ^ (178/100:ℝ)) := by
    rw [mul_pow, hB]; ring
  rw [eq, hC]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  calc r ^ 2 * A ^ (230/100:ℝ) ≤ r ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_left (hD.trans hE.le) hr2
    _ = A ^ 4 * r ^ 2 := by ring

private theorem rate_pos (k m : ℕ) : 0 < SKSharp.Twig.rate k m := by
  unfold SKSharp.Twig.rate
  positivity

private theorem rate_mul_le (k j m : ℕ) :
    24 * SKSharp.Twig.rate k m * SKSharp.Twig.rate j m ≤ SKSharp.Twig.rate (k + j + 5) m := by
  unfold SKSharp.Twig.rate
  have e : (k + j + 5) * (m + 1) ^ 2 = k * (m + 1) ^ 2 + j * (m + 1) ^ 2 + 5 * (m + 1) ^ 2 := by
    ring
  rw [e, pow_add, pow_add]
  have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have h32 : (24:ℝ) ≤ 2 ^ (5 * (m + 1) ^ 2) := by
    calc (24:ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (5 * (m + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) (by linarith)
  have hX : (0:ℝ) ≤ 2 ^ (k * (m + 1) ^ 2) * 2 ^ (j * (m + 1) ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h32 hX]

private theorem one_le_shortPoly (j : ℕ) : 1 ≤ SKSharp.UpperFlank.shortPolynomial j := by
  unfold SKSharp.UpperFlank.shortPolynomial
  have h : (1:ℝ) ≤ (j:ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  calc (1:ℝ) = 1 ^ 200 := (one_pow 200).symm
    _ ≤ ((j:ℝ) + 1) ^ 200 := pow_le_pow_left₀ zero_le_one h 200

private theorem rm_nonneg {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) (q : SKUpper.Level) :
    0 ≤ SKSharp.Path.replicaMoment b.D q 1 3 := by
  unfold SKSharp.Path.replicaMoment
  exact integral_nonneg fun _ => by positivity

private theorem band_facts {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) :
    0 < b.D.N ∧ 0 < b.r ∧ 0 < b.A ∧ 1 ≤ b.A ∧ b.M = f.β ^ 2 * b.A / b.r ^ 3 ∧ 0 < b.M := by
  have hN0 : 0 < b.D.N := by
    have h : b.D.N = b.row + 1 := b.hN
    omega
  have hβ : b.D.β = f.β := b.node.2.1
  have hρ : 0 < b.D.ρ := b.ht.1
  have hr : 0 < b.r := SKSharp.radius_pos hN0
  have hH : 0 < SKUpper.hardStart b.D.N := by
    have e : SKUpper.hardStart b.D.N = (SKSharp.radius b.D.N) ^ 2 := rfl
    rw [e]
    exact pow_pos hr 2
  have hA0 : 0 < b.A := div_pos hρ hH
  have hA1 : 1 ≤ b.A := by
    have hfl : b.A ^ (-(501/500:ℝ)) ≤ 1 := le_trans b.floor b.cap
    by_contra hlt
    have hlt' : b.A < 1 := not_le.mp hlt
    have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hA0 hlt' (by norm_num : (-(501/500:ℝ)) < 0)
    linarith
  have hc : b.M = b.D.β ^ 2 * (b.D.ρ / SKUpper.hardStart b.D.N) / (SKSharp.radius b.D.N) ^ 3 :=
    SKSharp.UpperFlank.physical_clockMass (D := b.D) hN0 rfl
  have hM : b.M = f.β ^ 2 * b.A / b.r ^ 3 := by
    rw [hc, hβ]
  have hβpos : 0 < f.β := by linarith [f.β₁]
  have hMpos : 0 < b.M := by
    rw [hM]
    exact div_pos (mul_pos (pow_pos hβpos 2) hA0) (pow_pos hr 3)
  exact ⟨hN0, hr, hA0, hA1, hM, hMpos⟩

private theorem cube_index {f : SKSharp.Twig.Fixed} {Z : Type} [MeasurableSpace Z]
    {b : SKSharp.Twig.Band f} (C : ℝ) (hC : SKSharp.Twig.Cube b C)
    (μ : Measure Z) (τ : Z → SKUpper.Level) (hτ : Measurable τ) (hμ : μ.map τ ≤ b.η) :
    Integrable (fun z => SKSharp.Path.replicaMoment b.D (τ z) 1 3) μ ∧
      ∫ z, SKSharp.Path.replicaMoment b.D (τ z) 1 3 ∂μ ≤ C * b.L ^ 2 / b.M := by
  obtain ⟨hint, hlist⟩ := hC (μ.map τ) hμ
  have hnn : ∀ q, 0 ≤ SKSharp.Path.replicaMoment b.D q 1 3 := fun q => rm_nonneg b q
  have habs : ∀ q, |SKSharp.Path.replicaMoment b.D q 1 3| = SKSharp.Path.replicaMoment b.D q 1 3 :=
    fun q => abs_of_nonneg (hnn q)
  have hmeas : AEStronglyMeasurable (fun q => SKSharp.Path.replicaMoment b.D q 1 3) (μ.map τ) :=
    hint.aestronglyMeasurable
  refine ⟨(integrable_map_measure hmeas hτ.aemeasurable).1 hint, ?_⟩
  have hEq : ∫ z, SKSharp.Path.replicaMoment b.D (τ z) 1 3 ∂μ
      = ∫ y, SKSharp.Path.replicaMoment b.D y 1 3 ∂(μ.map τ) :=
    (integral_map hτ.aemeasurable hmeas).symm
  have hL : ∫ y, SKSharp.Path.replicaMoment b.D y 1 3 ∂(μ.map τ)
      = SKSharp.UpperFlank.listAbs (μ.map τ) (fun q => SKSharp.Path.replicaMoment b.D q 1 3) := by
    simp only [SKSharp.UpperFlank.listAbs, habs]
  rw [hEq, hL]
  exact hlist

private theorem cubes_int {f : SKSharp.Twig.Fixed} {Z : Type} [MeasurableSpace Z]
    {b : SKSharp.Twig.Band f} {l : ℕ} (C : ℝ) (hC : SKSharp.Twig.Cube b C)
    (μ : Measure Z) (τ : Z → Fin l → SKUpper.Level)
    (hτ : ∀ i, Measurable (fun z => τ z i) ∧ μ.map (fun z => τ z i) ≤ b.η) :
    Integrable (fun z => ∑ i, SKSharp.Path.replicaMoment b.D (τ z i) 1 3) μ ∧
      ∫ z, ∑ i, SKSharp.Path.replicaMoment b.D (τ z i) 1 3 ∂μ
        ≤ (l : ℝ) * (C * b.L ^ 2 / b.M) := by
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin l)),
      Integrable (fun z => SKSharp.Path.replicaMoment b.D (τ z i) 1 3) μ :=
    fun i _ => (cube_index C hC μ (fun z => τ z i) (hτ i).1 (hτ i).2).1
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  calc ∑ i : Fin l, ∫ z, SKSharp.Path.replicaMoment b.D (τ z i) 1 3 ∂μ
      ≤ ∑ _i : Fin l, C * b.L ^ 2 / b.M :=
        Finset.sum_le_sum fun i _ => (cube_index C hC μ (fun z => τ z i) (hτ i).1 (hτ i).2).2
    _ = (l : ℝ) * (C * b.L ^ 2 / b.M) := by simp

private theorem i_le_last {f : SKSharp.Twig.Fixed} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : SKSharp.Twig.Band f} (s : SKSharp.Twig.Shift b Z a) (i : Fin s.l) : i ≤ s.last := by
  rw [Fin.le_def]
  have := i.isLt
  show (i : ℕ) ≤ s.l - 1
  omega

private theorem pointwise_L {f : SKSharp.Twig.Fixed} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : SKSharp.Twig.Band f} (s : SKSharp.Twig.Shift b Z a) (k : ℕ)
    (hSl : SKSharp.Twig.Slope b k) (hSC : SKSharp.Twig.SumControl b) (z : Z)
    (hmono : Monotone (s.τ z)) (hle : ∀ i, s.τ z i ≤ s.p z) (hlt : s.p z < s.p' z)
    (hδ : 0 < s.δ z) (hsl : b.slope (s.p z) (s.p' z) ≤ 3 * b.A ^ (52/100:ℝ) * s.δ z)
    (hA0 : 0 < b.A) (Bp : ℝ) (hBp : 0 ≤ Bp)
    (hraw : ∀ U, s.e.valid (s.o z) U →
      |SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U| ≤ Bp) :
    |s.L z| ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * Bp := by
  have hrate : 0 ≤ SKSharp.Twig.rate k s.m := (rate_pos k s.m).le
  have hA32 : 0 ≤ b.A ^ (52/100:ℝ) := Real.rpow_nonneg hA0.le _
  have hX : SKSharp.Twig.rate k s.m * b.slope (s.p z) (s.p' z)
      ≤ SKSharp.Twig.rate k s.m * (3 * b.A ^ (52/100:ℝ) * s.δ z) :=
    mul_le_mul_of_nonneg_left hsl hrate
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = max (SKSharp.Twig.rate k s.m * b.slope (s.p z) (s.p' z)) 0 :=
    ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact le_max_right _ _
  have hYle : Y ≤ SKSharp.Twig.rate k s.m * (3 * b.A ^ (52/100:ℝ) * s.δ z) := by
    rw [hY]
    exact max_le hX (mul_nonneg hrate (mul_nonneg (mul_nonneg (by norm_num) hA32) hδ.le))
  have hcoef : ∀ U, s.e.valid (s.o z) U →
      |SKSharp.Twig.coeff b s.e (s.τ z) (s.p' z) U - SKSharp.Twig.coeff b s.e (s.τ z) (s.p z) U|
        ≤ Y := by
    intro U hU
    rw [hY]
    exact le_max_of_le_left
      ((hSl s.m s.l s.hl s.e (s.τ z) hmono U hU (s.p z) (s.p' z) hle hlt.le).2)
  have hB : ∀ U, s.e.valid (s.o z) U →
      |SKSharp.Twig.coeff b s.e (s.τ z) (s.p' z) U * SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U
        - SKSharp.Twig.coeff b s.e (s.τ z) (s.p z) U * SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U|
        ≤ Y * Bp := by
    intro U hU
    have e1 : SKSharp.Twig.coeff b s.e (s.τ z) (s.p' z) U * SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U
        - SKSharp.Twig.coeff b s.e (s.τ z) (s.p z) U * SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U
        = (SKSharp.Twig.coeff b s.e (s.τ z) (s.p' z) U - SKSharp.Twig.coeff b s.e (s.τ z) (s.p z) U)
          * SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U := by ring
    rw [e1, abs_mul]
    exact mul_le_mul (hcoef U hU) (hraw U hU) (abs_nonneg _) hY0
  have hBnn : 0 ≤ Y * Bp := mul_nonneg hY0 hBp
  have hsc := hSC s.l s.e (s.τ z) hmono (s.G z) (s.p z) (s.p' z) (s.p z) (s.p z) hle hlt.le hle
    le_rfl (Y * Bp) hBnn hB
  have hLz : s.L z = (SKSharp.Twig.group b s.e (s.τ z) (s.G z) (s.p' z) (s.p z)
      - SKSharp.Twig.group b s.e (s.τ z) (s.G z) (s.p z) (s.p z)) / s.δ z := rfl
  rw [hLz, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
  have hYB : Y * Bp ≤ SKSharp.Twig.rate k s.m * (3 * b.A ^ (52/100:ℝ) * s.δ z) * Bp :=
    mul_le_mul_of_nonneg_right hYle hBp
  nlinarith [hsc, hYB]

private theorem scaled_core {f : SKSharp.Twig.Fixed} (C : ℝ) (k j : ℕ) (hC : 1 ≤ C)
    {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (b : SKSharp.Twig.Band f) (s : SKSharp.Twig.Shift b Z a)
    (hCube : SKSharp.Twig.Cube b C) (hSl : SKSharp.Twig.Slope b k) (hBo : SKSharp.Twig.Borel b)
    (hSC : SKSharp.Twig.SumControl b) (hR : SKSharp.Twig.Ready s)
    (hRaw : SKSharp.Twig.RawScale s j) :
    SKSharp.Twig.Scaled s (48 * 121 * (2:ℝ) ^ (k + j) * C / f.β ^ 2 + 1) (k + j + 5) := by
  obtain ⟨hN0, hr, hA0, hA1, hM, hMpos⟩ := band_facts b
  have : IsFiniteMeasure s.χ := s.finiteχ
  unfold SKSharp.Twig.Ready at hR
  obtain ⟨hχ1, hmp, hmp', hmδ, -, hτ, hae⟩ := hR
  unfold SKSharp.Twig.RawScale at hRaw
  unfold SKSharp.Twig.Scaled
  have hspan : ∀ᵐ z ∂s.χ, Monotone (s.τ z) := s.span.mono (fun z hz => hz.1)
  have hgood : ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ (∀ i, s.τ z i ≤ s.p z) ∧ s.p z < s.p' z ∧
      0 < s.δ z ∧ b.slope (s.p z) (s.p' z) ≤ 3 * b.A ^ (52/100:ℝ) * s.δ z ∧
      (∀ U, s.e.valid (s.o z) U →
        (s.m = 0 → s.S * |SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U|
            ≤ SKSharp.Twig.rate j s.m * s.Θ * SKSharp.Twig.cubes s z) ∧
        |SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U| ≤ SKSharp.Twig.rate j s.m * b.W ^ 2) := by
    filter_upwards [hspan, hae, hRaw] with z hmono hz hRz
    obtain ⟨hδh, hlt, htp, -, hsl⟩ := hz
    have hδ : 0 < s.δ z := lt_of_lt_of_le (SKSharp.UpperFlank.upperShift_pos hr hA0 s.m) hδh
    exact ⟨hmono, fun i => (hmono (i_le_last s i)).trans htp.le, hlt, hδ, hsl, hRz⟩
  have hBAE1 : ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ ∀ i, s.τ z i ≤ s.p' z ∧ s.τ z i ≤ s.p z := by
    filter_upwards [hgood] with z hz
    exact ⟨hz.1, fun i => ⟨(hz.2.1 i).trans hz.2.2.1.le, hz.2.1 i⟩⟩
  have hBAE2 : ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ ∀ i, s.τ z i ≤ s.p z ∧ s.τ z i ≤ s.p z := by
    filter_upwards [hgood] with z hz
    exact ⟨hz.1, fun i => ⟨hz.2.1 i, hz.2.1 i⟩⟩
  have hτm : ∀ i, Measurable (fun z => s.τ z i) := fun i => (hτ i).1
  have hV1 := hBo Z s.l s.e s.τ s.G s.p' s.p hτm s.mG hmp' hmp s.χ hBAE1
  have hV2 := hBo Z s.l s.e s.τ s.G s.p s.p hτm s.mG hmp hmp s.χ hBAE2
  have hLmeas : AEStronglyMeasurable s.L s.χ := by
    have hinv : AEStronglyMeasurable (fun z => (s.δ z)⁻¹) s.χ := hmδ.inv.aestronglyMeasurable
    have hprod := (hV1.sub hV2).mul hinv
    refine hprod.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, Pi.sub_apply, div_eq_mul_inv]
  have hLbd : ∀ᵐ z ∂s.χ, |s.L z| ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
      * (SKSharp.Twig.rate j s.m * b.W ^ 2) := by
    filter_upwards [hgood] with z hz
    exact pointwise_L s k hSl hSC z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hA0 _
      (mul_nonneg (rate_pos j s.m).le (sq_nonneg _))
      (fun U hU => (hz.2.2.2.2.2 U hU).2)
  have hLint : Integrable s.L s.χ := by
    refine (integrable_const (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
      * (SKSharp.Twig.rate j s.m * b.W ^ 2))).mono' hLmeas ?_
    filter_upwards [hLbd] with z hz
    rw [Real.norm_eq_abs]
    exact hz
  refine ⟨hLint, fun hm => ?_, fun hm => ?_⟩
  ·
    have hrk : SKSharp.Twig.rate k s.m = 2 ^ k := by
      unfold SKSharp.Twig.rate
      simp [hm]
    have hrj : SKSharp.Twig.rate j s.m = 2 ^ j := by
      unfold SKSharp.Twig.rate
      simp [hm]
    have hSne : s.S ≠ 0 := s.posS.ne'
    have hS : ∀ᵐ z ∂s.χ, s.S * |s.L z| ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
        * (SKSharp.Twig.rate j s.m * s.Θ) * SKSharp.Twig.cubes s z := by
      filter_upwards [hgood] with z hz
      have hcub0 : 0 ≤ SKSharp.Twig.cubes s z :=
        Finset.sum_nonneg fun i _ => rm_nonneg b _
      have hbp : ∀ U, s.e.valid (s.o z) U →
          |SKSharp.Twig.raw b s.e (s.τ z) (s.G z) (s.p z) U|
            ≤ SKSharp.Twig.rate j s.m * s.Θ * SKSharp.Twig.cubes s z / s.S := by
        intro U hU
        have h1 := (hz.2.2.2.2.2 U hU).1 hm
        rw [le_div_iff₀ s.posS]
        linarith [h1]
      have hBp : 0 ≤ SKSharp.Twig.rate j s.m * s.Θ * SKSharp.Twig.cubes s z / s.S :=
        div_nonneg (mul_nonneg (mul_nonneg (rate_pos j s.m).le s.posΘ.le) hcub0) s.posS.le
      have hb := pointwise_L s k hSl hSC z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hA0 _ hBp hbp
      have hS' := mul_le_mul_of_nonneg_left hb s.posS.le
      have e2 : s.S * (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
          * (SKSharp.Twig.rate j s.m * s.Θ * SKSharp.Twig.cubes s z / s.S))
          = 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
            * (SKSharp.Twig.rate j s.m * s.Θ) * SKSharp.Twig.cubes s z := by
        field_simp
      linarith [hS', e2]
    have hK0 : 0 ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
        * (SKSharp.Twig.rate j s.m * s.Θ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rate_pos k s.m).le)
        (Real.rpow_nonneg hA0.le _)) (mul_nonneg (rate_pos j s.m).le s.posΘ.le)
    have hcubes := cubes_int C hCube s.χ s.τ hτ
    have hl2 : (s.l : ℝ) ≤ 2 := by
      have : s.l ≤ 2 := by
        have := s.hl
        omega
      exact_mod_cast this
    have hc0 : 0 ≤ C * b.L ^ 2 / b.M :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hMpos.le
    have hgn : 0 ≤ᵐ[s.χ] fun z => s.S * |s.L z| :=
      Filter.Eventually.of_forall fun z => mul_nonneg s.posS.le (abs_nonneg _)
    have hSint : s.S * SKSharp.UpperFlank.listAbs s.χ s.L
        ≤ (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * s.Θ))
          * (2 * (C * b.L ^ 2 / b.M)) := by
      calc s.S * SKSharp.UpperFlank.listAbs s.χ s.L
          = ∫ z, s.S * |s.L z| ∂s.χ := by
            unfold SKSharp.UpperFlank.listAbs
            rw [integral_const_mul]
        _ ≤ ∫ z, (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * s.Θ))
              * SKSharp.Twig.cubes s z ∂s.χ :=
            integral_mono_of_nonneg hgn (hcubes.1.const_mul _) hS
        _ = (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * s.Θ))
              * ∫ z, SKSharp.Twig.cubes s z ∂s.χ := integral_const_mul _ _
        _ ≤ (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * s.Θ))
              * (2 * (C * b.L ^ 2 / b.M)) :=
            mul_le_mul_of_nonneg_left (hcubes.2.trans (mul_le_mul_of_nonneg_right hl2 hc0)) hK0
    have key : (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * s.Θ))
          * (2 * (C * b.L ^ 2 / b.M))
        = (48 * 2 ^ (k + j) * C / f.β ^ 2) * s.Θ * b.r ^ 3
            * (b.A ^ (52/100:ℝ) * b.L ^ 2 / b.A) := by
      rw [hM, hrk, hrj]
      have hAne : b.A ≠ 0 := hA0.ne'
      have hβne : f.β ≠ 0 := (by linarith [f.β₁] : (0:ℝ) < f.β).ne'
      have hrne : b.r ≠ 0 := hr.ne'
      field_simp
      ring
    have hab : b.A ^ (52/100:ℝ) * b.L ^ 2 / b.A ≤ 121 * b.A ^ (-(1/10):ℝ) := absorb_A hA1
    have hG0 : 0 ≤ 48 * 2 ^ (k + j) * C / f.β ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
    have hpre : 0 ≤ (48 * 2 ^ (k + j) * C / f.β ^ 2) * s.Θ * b.r ^ 3 :=
      mul_nonneg (mul_nonneg hG0 s.posΘ.le) (pow_nonneg hr.le 3)
    have hfin := mul_le_mul_of_nonneg_left hab hpre
    have hpos : 0 ≤ s.Θ * b.r ^ 3 * b.A ^ (-(1/10):ℝ) :=
      mul_nonneg (mul_nonneg s.posΘ.le (pow_nonneg hr.le 3)) (Real.rpow_nonneg hA0.le _)
    have hG0' : 0 ≤ 48 * 2 ^ (k + j) * C / f.β ^ 2 := hG0
    calc s.S * SKSharp.UpperFlank.listAbs s.χ s.L
        ≤ (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * s.Θ))
          * (2 * (C * b.L ^ 2 / b.M)) := hSint
      _ = (48 * 2 ^ (k + j) * C / f.β ^ 2) * s.Θ * b.r ^ 3
            * (b.A ^ (52/100:ℝ) * b.L ^ 2 / b.A) := key
      _ ≤ (48 * 2 ^ (k + j) * C / f.β ^ 2) * s.Θ * b.r ^ 3 * (121 * b.A ^ (-(1/10):ℝ)) := hfin
      _ = (48 * 121 * (2:ℝ) ^ (k + j) * C / f.β ^ 2) * s.Θ * b.r ^ 3 * b.A ^ (-(1/10):ℝ) := by
          ring
      _ ≤ (48 * 121 * (2:ℝ) ^ (k + j) * C / f.β ^ 2 + 1) * s.Θ * b.r ^ 3 * b.A ^ (-(1/10):ℝ) := by
          nlinarith [hpos]
  ·
    have hcle : 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * b.W ^ 2)
        ≤ SKSharp.Twig.rate (k + j + 5) s.m * b.A ^ 4 * b.r ^ 2 := by
      have hab := absorb_W (r := b.r) hA1
      have hRk := (rate_pos k s.m).le
      have hRj := (rate_pos j s.m).le
      have hkj : 0 ≤ 24 * SKSharp.Twig.rate k s.m * SKSharp.Twig.rate j s.m :=
        mul_nonneg (mul_nonneg (by norm_num) hRk) hRj
      have hnn : 0 ≤ b.A ^ 4 * b.r ^ 2 := mul_nonneg (pow_nonneg hA0.le 4) (sq_nonneg _)
      calc 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * b.W ^ 2)
          = (24 * SKSharp.Twig.rate k s.m * SKSharp.Twig.rate j s.m)
              * (b.A ^ (52/100:ℝ) * b.W ^ 2) := by ring
        _ ≤ (24 * SKSharp.Twig.rate k s.m * SKSharp.Twig.rate j s.m) * (b.A ^ 4 * b.r ^ 2) :=
              mul_le_mul_of_nonneg_left hab hkj
        _ ≤ SKSharp.Twig.rate (k + j + 5) s.m * (b.A ^ 4 * b.r ^ 2) :=
              mul_le_mul_of_nonneg_right (rate_mul_le k j s.m) hnn
        _ = SKSharp.Twig.rate (k + j + 5) s.m * b.A ^ 4 * b.r ^ 2 := by ring
    have hc0 : 0 ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
        * (SKSharp.Twig.rate j s.m * b.W ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rate_pos k s.m).le)
        (Real.rpow_nonneg hA0.le _)) (mul_nonneg (rate_pos j s.m).le (sq_nonneg _))
    have hI : SKSharp.UpperFlank.listAbs s.χ s.L
        ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ) * (SKSharp.Twig.rate j s.m * b.W ^ 2) := by
      unfold SKSharp.UpperFlank.listAbs
      calc ∫ z, |s.L z| ∂s.χ
          ≤ ∫ _z, 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
              * (SKSharp.Twig.rate j s.m * b.W ^ 2) ∂s.χ :=
            integral_mono_ae hLint.abs (integrable_const _) hLbd
        _ = s.χ.real Set.univ * (24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
              * (SKSharp.Twig.rate j s.m * b.W ^ 2)) := by
            rw [integral_const, smul_eq_mul]
        _ ≤ 24 * SKSharp.Twig.rate k s.m * b.A ^ (52/100:ℝ)
              * (SKSharp.Twig.rate j s.m * b.W ^ 2) := mul_le_of_le_one_left hc0 hχ1
    have hP := one_le_shortPoly s.j
    have hRn := (rate_pos (k + j + 5) s.m).le
    have hnn2 : 0 ≤ SKSharp.Twig.rate (k + j + 5) s.m * b.A ^ 4 * b.r ^ 2 :=
      mul_nonneg (mul_nonneg hRn (pow_nonneg hA0.le 4)) (sq_nonneg _)
    show SKSharp.UpperFlank.listAbs s.χ s.L
      ≤ SKSharp.Twig.rate (k + j + 5) s.m * SKSharp.UpperFlank.shortPolynomial s.j * b.A ^ 4 * b.r ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hP hnn2, hI, hcle]

public theorem TwigScaled : SKSharp.Twig.ScaledStatement := by
  intro f C k j hC
  refine ⟨48 * 121 * (2:ℝ) ^ (k + j) * C / f.β ^ 2 + 1, k + j + 5, ?_, ?_⟩
  · have hβ : 0 < f.β ^ 2 := pow_pos (by linarith [f.β₁]) 2
    have hG0 : 0 ≤ 48 * 121 * (2:ℝ) ^ (k + j) * C / f.β ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) hβ.le
    linarith
  · intro b Z _ a s hCube hSl hBo hSC hR hRaw
    exact scaled_core C k j hC b s hCube hSl hBo hSC hR hRaw

end SKSharp.Short.Proofs
