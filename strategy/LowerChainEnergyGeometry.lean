module
public import LowerChainRetained
public import LowerChainDensity
public import LowerScale
public import EnergyNearMoment
public import ShortThermalMatrix

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section

theorem Geometry.physical_clock_gap {D : Trial} {u W G C K κ v : ℝ} {n : ℕ}
    {d : Flank.Chain D W G} (F : Geometry d u C K) (hn : 0 < n)
    (hN : D.N = n) (hρ : D.ρ = radius n^2) (hW : radius n ≤ W)
    (hv : 0 < v) (hκ : 0 < κ) (hu₀ : v ≤ u-2*W) (hu₁ : u+2*W ≤ 1)
    (hCDF : ∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z) (i : ℕ) :
    (D.β^2*κ^2*v^2/(4*W^2))/(2:ℝ)^i ≤ elapsedClock D (d.r (i+1)) (d.r (i+2)) := by
  have hr := radius_pos hn
  have hmass := LowerTruncation.parameter_mass hn hN hρ
  have he : (LowerTruncation.parameter n)^192 = radius n^3 := by
    rw [show (192:ℕ)=64*3 by decide,pow_mul,LowerTruncation.parameter_pow]
  rw [he] at hmass
  refine F.clock_gap hv hκ hu₀ hu₁ (sq_nonneg _) ?_ hCDF i
  rw [hmass]
  calc
    _ ≤ D.β^2*(W^3/radius n^3) :=
      le_mul_of_one_le_right (sq_nonneg _)
        ((one_le_div (pow_pos hr 3)).mpr (pow_le_pow_left₀ hr.le hW 3))
    _ = _ := by ring

theorem near_mass_of_density {D : Trial} {a b : Level} {c d K η : ℝ}
    (hK : 0 ≤ K) (hη : 0 ≤ η) (hab : a ≤ b)
    (hd : ((freeMeasure D).map (Subtype.val : Level → ℝ)).restrict (Ioc c d) ≤
      ENNReal.ofReal K • volume.restrict (Ioc c d))
    (hc : c ≤ (a:ℝ)) (hb : (b:ℝ)+η ≤ d) :
    (D.profile.val : Measure Level).real (Energy.nearSupport η a b) ≤ K*((b:ℝ)+η-(a:ℝ)) := by
  let S := Energy.nearSupport η a b
  have hS : MeasurableSet S := Energy.measurableSet_nearSupport η a b
  have hS₀ : S ⊆ Ioi (0:Level) := fun _ hu => (show (0:Level) ≤ a from a.prop.1).trans_lt hu.1
  have h := congrArg (fun μ : Measure Level => μ.real S) (Thermal.freeMeasure_restrict_above D 0)
  simp only [measureReal_def,Measure.restrict_apply hS,inter_eq_left.mpr hS₀] at h
  change ((D.profile.val : Measure Level) S).toReal ≤ _
  rw [← h]
  exact open_interval_mass_of_density hK hd hc hb ((show (a:ℝ) ≤ b from hab).trans (le_add_of_nonneg_right hη))

end
end SKSharp.LowerChain
