module
public import Mathlib

@[expose] public section

open MeasureTheory

namespace SKSharp.Thermal
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Preorder I]
  {μ : Measure Ω} [IsFiniteMeasure μ] {F : Filtration I (inferInstance : MeasurableSpace Ω)}
  {m : I → Ω → ℝ}

private theorem orthogonal_increment (hM : Martingale m F μ) {s t : I} (hst : s ≤ t)
    {Z : Ω → ℝ} (hZa : StronglyMeasurable[F s] Z)
    {C : ℝ} (hZb : ∀ ω, ‖Z ω‖ ≤ C) :
    (∫ ω, Z ω * (m t ω - m s ω) ∂μ) = 0 := by
  let A := fun ω => m t ω - m s ω
  have hA : Integrable A μ := (hM.integrable t).sub (hM.integrable s)
  have hP : Integrable (fun ω => Z ω * A ω) μ :=
    hA.bdd_mul (hZa.mono (F.le s)).aestronglyMeasurable (.of_forall hZb)
  have hzero : μ[A | F s] =ᵐ[μ] 0 := by
    have hu := hM.2 s t hst
    have hs := condExp_of_stronglyMeasurable (F.le s) (hM.stronglyMeasurable s) (hM.integrable s)
    filter_upwards [condExp_sub (hM.integrable t) (hM.integrable s) (F s), hu] with ω hω hw
    change μ[m t - m s | F s] ω = _ at hω
    change μ[m t - m s | F s] ω = _
    rw [hω, Pi.sub_apply, hw, hs, sub_self, Pi.zero_apply]
  change ∫ ω, Z ω * A ω ∂μ = _
  rw [← integral_condExp (F.le s)]
  refine (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hZa hP hA)).trans ?_
  rw [← integral_zero]
  apply integral_congr_ae
  filter_upwards [hzero] with ω hω
  simp [hω]

def scalarB (μ : Measure Ω) (m : I → Ω → ℝ) (p q : I) : ℝ :=
  ∫ ω, m p ω * m q ω^3 - (m p ω)^2 * (m q ω)^2 ∂μ

def scalarE (μ : Measure Ω) (m : I → Ω → ℝ) (p q u : I) : ℝ :=
  ∫ ω, m p ω * m q ω * ((m u ω)^2 - (m q ω)^2) ∂μ

private theorem incrementSquare_integrable (hM : Martingale m F μ)
    (hb : ∀ t ω, |m t ω| ≤ 1) (p q : I) :
    Integrable (fun ω => (m q ω - m p ω)^2) μ := by
  have hM' (t : I) := (hM.stronglyMeasurable t).mono (F.le t)
  apply Integrable.of_bound (((hM' q).sub (hM' p)).measurable.pow_const 2).aestronglyMeasurable 4
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have hS : |m q ω - m p ω| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hb q ω) (hb p ω)).trans_eq (by norm_num))
  exact (pow_le_pow_left₀ (abs_nonneg _) hS 2).trans_eq (by norm_num)

theorem scalarB_abs_le_increment (hM : Martingale m F μ)
    (hb : ∀ t ω, |m t ω| ≤ 1) {p q : I} (hpq : p ≤ q) :
    |scalarB μ m p q| ≤ 4 * (∫ ω, (m q ω - m p ω)^2 ∂μ) := by
  let X := m p
  let S := fun ω => m q ω - X ω
  let Z := fun ω => X ω^3
  let R := fun ω => 2*(X ω)^2 + X ω*S ω
  have hXa := hM.stronglyMeasurable p
  have hXm := (hXa.mono (F.le p)).measurable
  have hSa : Measurable S := ((hM.stronglyMeasurable q).mono (F.le q)).measurable.sub hXm
  have hZa : StronglyMeasurable[F p] Z := (hXa.measurable.pow_const 3).stronglyMeasurable
  have hZb (ω : Ω) : ‖Z ω‖ ≤ 1 := by
    simp only [Z, Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb p ω) 3).trans_eq (one_pow _)
  have hR : Measurable R := ((hXm.pow_const 2).const_mul 2).add (hXm.mul hSa)
  have hRb (ω : Ω) : |R ω| ≤ 4 := by
    have hS : |S ω| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add (hb q ω) (hb p ω)).trans_eq (by norm_num))
    unfold R
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg (sq_nonneg _)]
    have hX2 : (X ω)^2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hb p ω) 2).trans_eq (one_pow _)
    nlinarith only [hX2, mul_le_mul (hb p ω) hS (abs_nonneg _) zero_le_one]
  have hS2 := incrementSquare_integrable hM hb p q
  have hRi : Integrable (fun ω => R ω * S ω^2) μ :=
    hS2.bdd_mul hR.aestronglyMeasurable (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hRb ω))
  have hZi : Integrable (fun ω => Z ω * S ω) μ :=
    ((hM.integrable q).sub (hM.integrable p)).bdd_mul
      (hZa.mono (F.le p)).aestronglyMeasurable (.of_forall hZb)
  have he (ω : Ω) : m p ω * m q ω^3 - (m p ω)^2 * (m q ω)^2 =
      Z ω * S ω + R ω * S ω^2 := by
    unfold Z S R X
    ring
  rw [scalarB]
  simp_rw [he]
  rw [integral_add hZi hRi, orthogonal_increment hM hpq hZa hZb, zero_add]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hS2.const_mul 4)
    (.of_forall fun ω => by
      change |R ω * S ω^2| ≤ 4 * S ω^2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (S ω))]
      exact mul_le_mul_of_nonneg_right (hRb ω) (sq_nonneg _))

theorem scalarE_abs_le_increment (hM : Martingale m F μ)
    (hb : ∀ t ω, |m t ω| ≤ 1) {p q u : I} (hpq : p ≤ q) (hqu : q ≤ u) :
    |scalarE μ m p q u| ≤ ∫ ω, (m u ω - m q ω)^2 ∂μ := by
  let X := m p
  let Y := m q
  let S := fun ω => m u ω - Y ω
  let Z := fun ω => 2*X ω*(Y ω)^2
  let R := fun ω => X ω*Y ω
  have hXa := (hM.stronglyMeasurable p).mono (F.mono hpq)
  have hYa := hM.stronglyMeasurable q
  have hZa : StronglyMeasurable[F q] Z :=
    ((hXa.measurable.const_mul 2).mul (hYa.measurable.pow_const 2)).stronglyMeasurable
  have hZb (ω : Ω) : ‖Z ω‖ ≤ 2 := by
    simp only [Z, Real.norm_eq_abs, abs_mul, abs_pow]
    have hY : |Y ω|^2 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) (hb q ω) 2).trans_eq (one_pow _)
    have hX := hb p ω
    have hC : |(2 : ℝ)| = 2 := by norm_num
    rw [hC]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num))
      hY (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hR : Measurable R := ((hXa.mono (F.le q)).mul (hYa.mono (F.le q))).measurable
  have hRb (ω : Ω) : |R ω| ≤ 1 := by
    simp only [R, abs_mul]
    exact (mul_le_mul (hb p ω) (hb q ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hS2 := incrementSquare_integrable hM hb q u
  have hRi : Integrable (fun ω => R ω * S ω^2) μ :=
    hS2.bdd_mul hR.aestronglyMeasurable (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hRb ω))
  have hZi : Integrable (fun ω => Z ω * S ω) μ :=
    ((hM.integrable u).sub (hM.integrable q)).bdd_mul
      (hZa.mono (F.le q)).aestronglyMeasurable (.of_forall hZb)
  have he (ω : Ω) : m p ω * m q ω * ((m u ω)^2 - (m q ω)^2) =
      Z ω * S ω + R ω * S ω^2 := by
    unfold Z S R X Y
    ring
  rw [scalarE]
  simp_rw [he]
  rw [integral_add hZi hRi, orthogonal_increment hM hqu hZa hZb, zero_add]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hS2
    (.of_forall fun ω => by
      change |R ω * S ω^2| ≤ S ω^2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (S ω))]
      exact (mul_le_mul_of_nonneg_right (hRb ω) (sq_nonneg _)).trans_eq (one_mul _))

theorem scalar_increment_add (hM : Martingale m F μ)
    (hb : ∀ t ω, |m t ω| ≤ 1) {p q u : I} (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ ω, (m u ω - m p ω)^2 ∂μ) =
      (∫ ω, (m q ω - m p ω)^2 ∂μ) + ∫ ω, (m u ω - m q ω)^2 ∂μ := by
  let S := fun ω => m q ω - m p ω
  let T := fun ω => m u ω - m q ω
  have hSa := (hM.stronglyMeasurable q).sub ((hM.stronglyMeasurable p).mono (F.mono hpq))
  have hSb (ω : Ω) : ‖S ω‖ ≤ 2 := (Real.norm_eq_abs _).trans_le
    ((abs_sub _ _).trans ((add_le_add (hb q ω) (hb p ω)).trans_eq (by norm_num)))
  have hST : Integrable (fun ω => S ω * T ω) μ :=
    ((hM.integrable u).sub (hM.integrable q)).bdd_mul
      (hSa.mono (F.le q)).aestronglyMeasurable (.of_forall hSb)
  have hS2 := incrementSquare_integrable hM hb p q
  have hT2 := incrementSquare_integrable hM hb q u
  have he (ω : Ω) : (m u ω - m p ω)^2 = S ω^2 + T ω^2 + 2*(S ω*T ω) := by
    unfold S T
    ring
  simp_rw [he]
  have hi : Integrable (fun ω => S ω^2 + T ω^2) μ := hS2.add hT2
  have hzero : (∫ ω, S ω*T ω ∂μ) = 0 := orthogonal_increment hM hqu hSa hSb
  rw [integral_add hi (hST.const_mul 2), integral_add hS2 hT2, integral_const_mul,
    hzero, mul_zero, add_zero]

theorem incrementSquare_eq_diff (hM : Martingale m F μ)
    (hb : ∀ t ω, |m t ω| ≤ 1) {s t : I} (hst : s ≤ t) :
    (∫ ω, (m t ω - m s ω)^2 ∂μ) =
      (∫ ω, (m t ω)^2 ∂μ) - ∫ ω, (m s ω)^2 ∂μ := by
  have hI (r : I) : Integrable (fun ω => (m r ω)^2) μ := by
    apply Integrable.of_bound
      (((hM.stronglyMeasurable r).mono (F.le r)).measurable.pow_const 2).aestronglyMeasurable 1
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb r ω) 2).trans_eq (one_pow _)
  have hB (ω : Ω) : ‖m s ω‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hb s ω)
  have hi : Integrable (fun ω => m s ω*(m t ω-m s ω)) μ :=
    ((hM.integrable t).sub (hM.integrable s)).bdd_mul
      ((hM.stronglyMeasurable s).mono (F.le s)).aestronglyMeasurable (.of_forall hB)
  have hzero := orthogonal_increment hM hst (hM.stronglyMeasurable s) hB
  have he (ω : Ω) : (m t ω - m s ω)^2 =
      ((m t ω)^2 - (m s ω)^2) - 2*(m s ω*(m t ω-m s ω)) := by ring
  simp_rw [he]
  have hDiff : Integrable (fun ω => (m t ω)^2 - (m s ω)^2) μ := (hI t).sub (hI s)
  rw [integral_sub hDiff (hi.const_mul 2), integral_sub (hI t) (hI s), integral_const_mul,
    hzero, mul_zero, sub_zero]

theorem scalar_common_coefficients (hM : Martingale m F μ)
    (hb : ∀ t ω, |m t ω| ≤ 1) {p q u : I} (hpq : p ≤ q) (hqu : q ≤ u) :
    |scalarB μ m p q + scalarE μ m p q u| + |scalarE μ m p q u| ≤
      4 * (∫ ω, (m u ω - m p ω)^2 ∂μ) := by
  have hB := scalarB_abs_le_increment hM hb hpq
  have hE := scalarE_abs_le_increment hM hb hpq hqu
  have hS := scalar_increment_add hM hb hpq hqu
  have h0 : 0 ≤ ∫ ω, (m u ω - m q ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith only [add_le_add_right (abs_add_le (scalarB μ m p q) (scalarE μ m p q u))
    |scalarE μ m p q u|, hB, hE, hS, h0]

end
end SKSharp.Thermal
