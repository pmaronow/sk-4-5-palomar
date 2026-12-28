module
public import SX.Short.Statements.GrowthBase
public import UShortTrialRank
public import UActualClock
public import WeakClock
public import UWindowScale
public import Release
public import ExactOrder

namespace SKSharp.Short.Proofs

private theorem clock_scale_identity (D : SKUpper.Trial) (N : ℕ) (b : ℝ) (hN0 : 0 < N)
    (hN : D.N = N) (hb : D.β = b) :
    SKUpper.clockMass D.N D.β D.ρ =
      b ^ 2 * (D.ρ / SKUpper.hardStart D.N) / (SKSharp.radius D.N) ^ 3 := by
  rw [SKSharp.UpperFlank.physical_clockMass hN0 hN, hb, hN]

private theorem row_scales {p : SKSharp.GrowthSetup} {N : ℕ} (R : SKSharp.GrowthRow p N)
    (hN2 : 2 ≤ N) (k : ℕ) : SKSharp.growthScales R k := by
  have hN0 : 0 < N := by omega
  obtain ⟨hNO, hβO, hρO, -⟩ := R.node
  have hNd : R.D.N = N := hNO
  have hβd : R.D.β = p.β := hβO
  have hρd : R.D.ρ = R.ρ := hρO
  have hρ' : SKUpper.hardStart R.O.N ≤ R.O.ρ := by
    rw [hNO, hρO]
    exact R.hρ
  have hhalf : R.D.ρ ≤ 1 / 2 := by
    rw [hρd]
    exact R.half
  have hN2' : 2 ≤ R.D.N := by
    rw [hNd]
    exact hN2
  have hpen : SKUpper.Penalized R.D (SKSharp.trialCenter R.O) := R.pen
  obtain ⟨clock, mass⟩ := SKSharp.trialCenterClock R.O R.D hρ' hN2' hhalf hpen
  have hfull := SKSharp.UpperFlank.trial_full_rank_controls R.O R.D hρ' hN2' hhalf hpen
  have hpos : 0 < R.D.ρ := hpen.1
  have hβ1 : 1 < R.D.β := by
    rw [hβd]
    exact p.hβ
  have hmom : SKUpper.MomentTrial R.D :=
    ⟨hN2', hβ1, hpos, (SKSharp.native.slope.1 R.D (SKSharp.trialCenter R.O) hpen).2⟩
  have hH0 : 0 < SKUpper.hardStart N := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN0) _) 2
  have hρR : 0 < R.ρ := lt_of_lt_of_le hH0 R.hρ
  have hA : 1 ≤ R.D.ρ / SKUpper.hardStart R.D.N := by
    rw [hNd, hρd, one_le_div hH0]
    exact R.hρ
  have hA0 : 0 < R.D.ρ / SKUpper.hardStart R.D.N := zero_lt_one.trans_le hA
  have hr : 0 < SKSharp.radius R.D.N := by
    rw [hNd]
    exact SKSharp.radius_pos hN0
  have hr1 : SKSharp.radius R.D.N ≤ 1 := by
    rw [hNd]
    exact SKSharp.radius_le hN0
  have hv : 0 < SKUpper.bandValue R.D.s R.i := by
    unfold SKUpper.bandValue
    exact mul_pos (pow_pos (by norm_num : (0:ℝ) < 2) _) R.D.floorRange.1
  have hH : 0 < SKSharp.rankWidth (SKSharp.radius R.D.N) (R.D.ρ / SKUpper.hardStart R.D.N) :=
    mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hHW : SKSharp.rankWidth (SKSharp.radius R.D.N) (R.D.ρ / SKUpper.hardStart R.D.N) ≤
      SKSharp.UpperFlank.width (SKSharp.radius R.D.N) (R.D.ρ / SKUpper.hardStart R.D.N) := by
    unfold SKSharp.rankWidth SKSharp.UpperFlank.width
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1 / 250 : ℝ) ≤ 89 / 100)) hr.le
  have hM1 : SKUpper.clockMass R.D.N R.D.β R.D.ρ = (R.D.N : ℝ) * (R.D.β ^ 2 * R.D.ρ) := rfl
  have hMpos : 0 < SKUpper.clockMass R.D.N R.D.β R.D.ρ := by
    rw [hM1, hNd, hβd, hρd]
    exact mul_pos (Nat.cast_pos.mpr hN0) (mul_pos (pow_pos (zero_lt_one.trans p.hβ) 2) hρR)
  have hMeq : SKUpper.clockMass R.D.N R.D.β R.D.ρ =
      p.β ^ 2 * (R.D.ρ / SKUpper.hardStart R.D.N) / (SKSharp.radius R.D.N) ^ 3 :=
    clock_scale_identity R.D N p.β hN0 hNd hβd
  have hpw : 0 ≤ SKSharp.pressureWidth R.D := by
    by_contra hneg
    have hlt := not_le.mp hneg
    nlinarith [R.cdf.width_nonneg, p.hCw]
  have hpw2 : SKSharp.pressureWidth R.D ≤ p.Cw * SKSharp.pressureWidth R.D := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p.hCw) hpw]
  have hWeak : SKSharp.WeakClock R.D := SKSharp.WeakClock.of_upper clock
  have hatom : ∀ y, SKUpper.freeMeasure R.D {y} = 0 :=
    fun y => SKSharp.trialCenterAtomless R.O R.D hρ' hpen y
  unfold SKSharp.growthScales
  exact ⟨hN2, hNd, hβd, hρd, hmom, hr, hr1, hA, hv, hH, hHW, hMpos, hMeq, hpw2, hWeak,
    mass, hatom, hfull.1, hfull.2⟩

public theorem GrowthScales : SKSharp.GrowthScalesStatement := by
  unfold SKSharp.GrowthScalesStatement SKSharp.GrowthReady
  intro p
  refine Filter.Eventually.of_forall (fun k => ?_)
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN2 R
  exact row_scales R hN2 k

end SKSharp.Short.Proofs
