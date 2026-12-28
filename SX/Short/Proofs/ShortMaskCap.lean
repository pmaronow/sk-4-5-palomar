module
public import SX.Short.Statements.Mask
import EnergyThermalUpperGeometry

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology SKUpper
open scoped Classical
open UpperFlank BudgetScale

private theorem imageMultiplier_nonneg_of_two_le (D : Trial) (hN : 2 ≤ D.N) (z : ℝ) :
    0 ≤ imageMultiplier D z := by
  have hd : 0 ≤ scalarSpeed D := by
    have h := SKSharp.Energy.thermalSpeed_half_le D hN
    have hb : 0 ≤ D.β ^ 2 / 2 := by positivity
    linarith
  unfold imageMultiplier HexagonPaper.scalarVarianceK FRSB.curvatureMoment2
  exact mul_nonneg hd (integral_nonneg fun _ => sq_nonneg _)

private theorem tendsto_root_pow_forty :
    Tendsto (fun n : ℕ => (root n) ^ 40) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => root n) atTop (𝓝 0) := by
    have h1 : (fun n : ℕ => root n) = fun n : ℕ => (n : ℝ) ^ (-(1 / 500 : ℝ)) := by
      funext n
      unfold root SKSharp.radius
      rw [← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      norm_num
    rw [h1]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 500)).comp
      tendsto_natCast_atTop_atTop
  have h40 := hroot.pow 40
  rwa [show ((0 : ℝ)) ^ 40 = 0 by norm_num] at h40

public theorem ShortMaskCap : SKSharp.ShortMaskCapStatement := by
  intro s
  obtain ⟨C, hC, hup⟩ := SKSharp.Energy.actualImageMultiplier_upper s.beta
  have hdecay : Tendsto (fun n : ℕ => C * (s.Q * (root n) ^ 40)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => C * (s.Q * (root n) ^ 40)) atTop
        (𝓝 (C * (s.Q * 0))) := (tendsto_root_pow_forty.const_mul s.Q).const_mul C
    simpa only [mul_zero] using h2
  have hev : ∀ᶠ n : ℕ in atTop, C * (s.Q * (root n) ^ 40) < 1 :=
    (tendsto_order.1 hdecay).2 1 one_pos
  filter_upwards [hev] with n hn x
  apply ae_of_all
  intro q
  have hN : x.D.N = n := x.time.1
  have hN2 : 2 ≤ x.D.N := by rw [hN]; exact x.size
  have hz : ((varianceMap x.D q : Level) : ℝ) ∈ Icc (0 : ℝ) 1 := (varianceMap x.D q).2
  have hup' : imageMultiplier x.D ((varianceMap x.D q : Level) : ℝ) ≤
      1 + C * pressureWidth x.D :=
    hup n x.size x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty _ hz
  have hlow : 0 ≤ imageMultiplier x.D ((varianceMap x.D q : Level) : ℝ) :=
    imageMultiplier_nonneg_of_two_le x.D hN2 _
  have hdelta := x.delta
  have hR : 0 ≤ s.Q * (root n) ^ 40 := mul_nonneg (by linarith [s.q]) (by positivity)
  have hpW : pressureWidth x.D ≤ s.Q * (root n) ^ 40 := by
    by_cases h : 0 ≤ pressureWidth x.D
    · have hm := mul_nonneg (sub_nonneg.mpr s.cw) h
      nlinarith [hdelta, hm]
    · linarith
  have hCpW : C * pressureWidth x.D ≤ C * (s.Q * (root n) ^ 40) :=
    mul_le_mul_of_nonneg_left hpW hC.le
  rw [abs_le]
  constructor <;> linarith

end SKSharp.Short.Proofs
