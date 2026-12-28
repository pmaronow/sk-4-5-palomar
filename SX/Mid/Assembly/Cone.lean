module
public import SX.Mid.Statements.Cone

@[expose] public section

open MeasureTheory SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

theorem midCone_of_parts (integrals : MidConeIntegralsStatement)
    (cost : MidConeCostStatement) : MidConeStatement := by
  intro β far hβ hfar
  obtain ⟨R₁, hR₁, pay⟩ := cost β far hβ hfar
  refine ⟨R₁, hR₁, ?_⟩
  intro R hR D i Creg hDB hLate hv trial band π hfinite hlater
  have hA := zero_lt_one.trans_le (centerScales D trial.time.1).1
  have hB : 0 < nativeNearHeight D :=
    mul_pos (radius_pos D.positiveSize) (Real.rpow_pos_of_pos hA _)
  refine ⟨integrals D _ hB.le π hfinite, ?_⟩
  have hQ : 0 ≤ 3 * far := mul_nonneg (by norm_num) hfar.le
  have hprice := late_actualCone_price D trial.moment trial.time.1 D.timeRange.2
    i hv band.survivor.band hQ band.range hlater hLate
  have hcoeff := pay R hR _ (upperLogSize_ge_one D.N)
  rw [← hDB] at hcoeff
  exact hprice.trans (mul_le_mul_of_nonneg_right hcoeff
    (mul_nonneg (pow_nonneg (radius_pos D.positiveSize).le 4) (Real.rpow_nonneg hA.le _)))

end
end SKSharp
