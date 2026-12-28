module
public import SX.Errors.Statements.Run
public import KPlacementRectangleWeight
public import KScalarNativeWeights
public import HeatCubicWeightRun
public import HeatCubicWindowMotion
public import SitesPrices

namespace SKSharp.Errors.Proofs

open MeasureTheory Set SKUpper
open scoped Classical

private theorem cdf_mem_Icc (D : SKUpper.Trial) (q : SKUpper.Level) :
    SKUpper.cdf D q ∈ Icc (0:ℝ) 1 :=
  Set.mem_Icc.mpr ⟨Paper.parisiCDF_nonneg D.profile.val (q:ℝ),
    Paper.parisiCDF_le_one D.profile.val (q:ℝ)⟩

private theorem strictMono_of_weakClock (D : SKUpper.Trial) (hW : SKSharp.WeakClock D) :
    StrictMono (SKUpper.varianceMap D) := by
  obtain ⟨-, -, -, -, hφ, -⟩ := hW
  exact hφ

private theorem right_eq_cdf (D : SKUpper.Trial) (q : SKUpper.Level) :
    (SKSharp.errWeights D).right q = SKUpper.cdf D q := by
  have hlo : 0 < D.s := D.floorRange.1
  have hhi : D.s ≤ 1/2 := D.floorRange.2
  have hs : D.s ∈ Icc (0:ℝ) 1 := Set.mem_Icc.mpr ⟨hlo.le, by linarith⟩
  exact (SKSharp.Scalar.nativeScalarWeights_right_eq_ofFree D.profile.val D.s hs
    D.profile.property q).symm

private theorem left_eq_right (D : SKUpper.Trial) (hφ : StrictMono (SKUpper.varianceMap D))
    (hM : SKUpper.VarianceClockMassTransport D) :
    (SKSharp.errWeights D).left = (SKSharp.errWeights D).right :=
  SKSharp.Heat.CompactWeights.ofFree_cdf_eq D.s (SKUpper.freeMeasure D)
    (SKSharp.Heat.Placement.trialFree_atomless D hφ hM)

private theorem bounded_errWeights (D : SKUpper.Trial) (hφ : StrictMono (SKUpper.varianceMap D))
    (hM : SKUpper.VarianceClockMassTransport D) :
    (SKSharp.errWeights D).Bounded 1 1 := by
  have hlo : 0 < D.s := D.floorRange.1
  have hm : (SKSharp.errWeights D).free.real univ ≤ 1 := by
    have h := SKSharp.Heat.Sites.freeMass D
    show (SKUpper.freeMeasure D).real univ ≤ 1
    linarith
  have hw : ∀ q, (SKSharp.errWeights D).right q ∈ Icc (0:ℝ) 1 := fun q => by
    rw [right_eq_cdf D q]
    exact cdf_mem_Icc D q
  exact SKSharp.Heat.CompactTree.bounded_one (SKSharp.errWeights D)
    (left_eq_right D hφ hM) hm hw

private theorem gain_mem_Icc (D : SKUpper.Trial) (p : SKUpper.Level) :
    SKSharp.errGain D p ∈ Icc (0:ℝ) 2 := by
  obtain ⟨h1a, h1b⟩ := Set.mem_Icc.mp (cdf_mem_Icc D p)
  have h2a : (0:ℝ) ≤ (SKUpper.varianceMap D p : ℝ) := (SKUpper.varianceMap D p).property.1
  have h2b : (SKUpper.varianceMap D p : ℝ) ≤ 1 := (SKUpper.varianceMap D p).property.2
  unfold SKSharp.errGain
  exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩

private theorem errWeightData_of (D : SKUpper.Trial) (p : SKUpper.Level)
    (hφ : StrictMono (SKUpper.varianceMap D)) (hM : SKUpper.VarianceClockMassTransport D) :
    SKSharp.ErrWeightData D p where
  bound := bounded_errWeights D hφ hM
  left := (congrFun (left_eq_right D hφ hM) p).trans (right_eq_cdf D p)
  right := right_eq_cdf D p
  mass := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  gain := gain_mem_Icc D p
  nonneg := fun h => by
    unfold SKSharp.errWeight
    split
    · exact (Set.mem_Icc.mp (gain_mem_Icc D p)).1
    · exact zero_le_one

public theorem Weights : SKSharp.ErrWeightsStatement := by
  unfold SKSharp.ErrWeightsStatement
  intro D hW hM
  have hφ := strictMono_of_weakClock D hW
  exact ⟨fun q => SKSharp.Heat.Placement.trialFree_atomless D hφ hM q,
    fun p => errWeightData_of D p hφ hM⟩

end SKSharp.Errors.Proofs
