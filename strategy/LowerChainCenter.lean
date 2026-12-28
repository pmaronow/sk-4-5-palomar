module
public import LowerChainRadius
public import EnergyTailClock

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section
open SKSharp.Path

theorem Geometry.center_clock {D : Trial} {u W G C K κ v m : ℝ}
    {d : Flank.Chain D W G} (F : Geometry d u C K)
    (hv : 0 < v) (hκ : 0 < κ) (hu₀ : v ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (_hm : 0 < m) (hM : m ≤ clockMass D.N D.β D.ρ*W^3)
    (hCDF : ∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z)
    (q : Level) (hq : (q:ℝ) = u) :
    q ∈ Icc (d.l 0) (d.r 0) ∧ q < d.r 0 ∧
      m*(κ*v)^2/W^2 ≤ elapsedClock D q (d.r 0) := by
  have hW := d.active
  have hu₀' := hv.le.trans hu₀
  have hq₀ : (d.l 0:ℝ) = u-W := by rw [F.left_eq,leftLevel_real hW.le hu₀' hu₁,halfWidth_zero]
  have hq₁ : (d.r 0:ℝ) = u+W := by rw [F.right_eq,rightLevel_real hW.le hu₀' hu₁,halfWidth_zero]
  have hqL : d.l 0 ≤ q := by change (d.l 0:ℝ) ≤ q; rw [hq₀,hq]; linarith only [hW]
  have hqR : q < d.r 0 := by change (q:ℝ) < d.r 0; rw [hq₁,hq]; linarith only [hW]
  have hqV : v ≤ (q:ℝ) := by rw [hq]; linarith only [hu₀,hW]
  have hCDFq : κ*v ≤ cdf D q :=
    (mul_le_mul_of_nonneg_left hqV hκ.le).trans (hCDF _ q.prop)
  have he := Energy.elapsedClock_lower D (d.frame 0).active (mul_nonneg hκ.le hv.le) q (d.r 0) hqR.le hCDFq
  refine ⟨⟨hqL,hqR.le⟩,hqR,?_⟩
  rw [hq,hq₁,add_sub_cancel_left] at he
  calc
    _ ≤ (clockMass D.N D.β D.ρ*W^3)*(κ*v)^2/W^2 := by gcongr
    _ = clockMass D.N D.β D.ρ*(κ*v)^2*W := by field_simp
    _ ≤ _ := he

theorem riskRadius_bound {D : Trial} {q t : Level} {B W : ℝ} (hB : 0 < B) (hW : 0 < W)
    (hClock : B/W^2 ≤ elapsedClock D q t) (k : ℕ) :
    2*riskRadius D q t k ≤ (2*Real.sqrt (4320*(k:ℝ)/B))*W := by
  unfold riskRadius
  have hL : 4320*(k:ℝ)/elapsedClock D q t ≤ 4320*(k:ℝ)/(B/W^2) :=
    div_le_div_of_nonneg_left (by positivity) (div_pos hB (sq_pos_of_pos hW)) hClock
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [div_div_eq_mul_div,show 4320*(k:ℝ)*W^2/B = (4320*k/B)*W^2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 4320*(k:ℝ)/B),Real.sqrt_sq hW.le,mul_assoc]

end
end SKSharp.LowerChain
