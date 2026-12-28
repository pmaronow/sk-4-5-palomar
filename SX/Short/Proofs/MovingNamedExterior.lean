module
public import SX.Short.Statements.MovingDistinct

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

private lemma sides_absorb (hh j k : ℕ) (hk : 2 * j + 1 ≤ k) :
    2 * (SKSharp.Sides.price hh j) ^ 2 ≤ SKSharp.Sides.price hh k := by
  unfold SKSharp.Sides.price
  have h1 : (2 * j + 1) * (hh + 1) ^ 2 ≤ k * (hh + 1) ^ 2 := Nat.mul_le_mul_right _ hk
  have h2 : 1 ≤ (hh + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos hh)
  have h3 : 1 + 2 * (j * (hh + 1) ^ 2) ≤ k * (hh + 1) ^ 2 := by nlinarith
  have e : 2 * ((2:ℝ) ^ (j * (hh + 1) ^ 2)) ^ 2 = (2:ℝ) ^ (1 + 2 * (j * (hh + 1) ^ 2)) := by
    ring
  rw [e]
  exact pow_le_pow_right₀ (by norm_num) h3

private lemma real_bound_two {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hμ : μ.real univ ≤ 2) (hf : ∀ᵐ r ∂μ, |f r| ≤ B) :
    |∫ r, f r ∂μ| ≤ 2 * B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (by simpa only [Real.norm_eq_abs] using hf)
  calc |∫ r, f r ∂μ| = ‖∫ r, f r ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ B * μ.real univ := h
    _ ≤ B * 2 := mul_le_mul_of_nonneg_left hμ hB
    _ = 2 * B := mul_comm _ _

public theorem MovingNamedExterior : SKSharp.MovingPlacement.MovingNamedExteriorStatement := by
  unfold SKSharp.MovingPlacement.MovingNamedExteriorStatement SKSharp.MovingAfter
  intro s j
  filter_upwards [Filter.eventually_ge_atTop (2 * j + 1)] with k hk
  refine Filter.Eventually.of_forall (fun n x f h d hF => ?_)
  obtain ⟨⟨hbal, hgrid⟩, hsl⟩ := hF
  unfold SKSharp.movingExteriorPrice
  intro hs a ha b hb
  obtain ⟨c, hcov, hpay⟩ := hsl hs
  have hm := hcov.1

  have hmono : StrictMono (varianceMap x.D) := by
    obtain ⟨-, -, -, -, h5, -⟩ := f.hc
    exact h5
  have hΔ : 0 ≤ (varianceMap x.D b : ℝ) - varianceMap x.D a := by
    have hle : varianceMap x.D a ≤ varianceMap x.D b := hmono.monotone hb.1
    have hle' : (varianceMap x.D a : ℝ) ≤ varianceMap x.D b := by exact_mod_cast hle
    linarith

  have hfree : (freeMeasure x.D) univ ≤ 1 := by
    rw [freeMeasure, parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [x.D.floorRange.1])
  have hmarks1 : (SKSharp.MovingPlacement.marks x.D) univ ≤ 2 := by
    unfold SKSharp.MovingPlacement.marks
    rw [Measure.add_apply, Measure.dirac_apply_of_mem (mem_univ _)]
    calc freeMeasure x.D univ + 1 ≤ 1 + 1 := add_le_add hfree le_rfl
      _ = 2 := one_add_one_eq_two
  have hmass : (SKSharp.MovingPlacement.marks x.D).real univ ≤ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by rw [ENNReal.ofReal_ofNat]; exact hmarks1)
  have : IsFiniteMeasure (SKSharp.MovingPlacement.marks x.D) :=
    ⟨lt_of_le_of_lt hmarks1 (by norm_num)⟩

  have hS := SKSharp.Sides.price_pos h j
  have hsz : 0 ≤ d.size := Real.sqrt_nonneg _
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have harm : 0 ≤ d.arm := by
    unfold SKSharp.MovingProbe.arm
    exact add_nonneg (Real.rpow_nonneg hr.le _) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have hpj : d.price j = SKSharp.Sides.price h j * (1 + d.size) := rfl
  have hpk : d.price k = SKSharp.Sides.price h k * (1 + d.size) := rfl
  have hX : 0 ≤ (1 + d.size) * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm :=
    mul_nonneg (mul_nonneg (by linarith) hΔ) harm
  have hB : 0 ≤ d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm := by
    rw [hpj]
    exact mul_nonneg (mul_nonneg (mul_nonneg hS.le (by linarith)) hΔ) harm

  have hcell : ∀ i : Fin c.m,
      |∫ r, ∫ y, c.a i (r, y) * SKSharp.MovingPlacement.change d a b (c.e i) (c.slot x.D i r y)
        ∂SKSharp.MovingPlacement.rho x.D (c.fresh i) ∂SKSharp.MovingPlacement.marks x.D|
        ≤ 2 * (d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm) := by
    intro i
    have hP := hpay a ha b hb i
    dsimp only at hP
    exact real_bound_two hB hmass hP.2

  rw [hbal hs a ha b hb, hgrid hs a ha b hb c hcov]
  unfold SKSharp.MovingPlacement.Grid.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hcell i).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hpk]
  have hkey := sides_absorb h j k hk
  have hm' : (c.m : ℝ) ≤ SKSharp.Sides.price h j := hm
  calc (c.m : ℝ) * (2 * (d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm))
      ≤ SKSharp.Sides.price h j *
          (2 * (d.price j * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm)) :=
        mul_le_mul_of_nonneg_right hm' (by linarith [hB])
    _ = (2 * (SKSharp.Sides.price h j) ^ 2) *
          ((1 + d.size) * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm) := by
        rw [hpj]; ring
    _ ≤ SKSharp.Sides.price h k *
          ((1 + d.size) * ((varianceMap x.D b : ℝ) - varianceMap x.D a) * d.arm) :=
        mul_le_mul_of_nonneg_right hkey hX
    _ = SKSharp.Sides.price h k * (1 + d.size) * ((varianceMap x.D b : ℝ) - varianceMap x.D a)
          * d.arm := by ring

end SKSharp.Short.Proofs
