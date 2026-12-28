module
public import ShortThermalBranchRead

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable {D : Trial} {p q u : Level}

theorem longitudinal_projection_zero (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    (Path.law D)[longitudinalResidual D q | Path.past D q] =ᵐ[Path.law D] 0 :=
  (directionProjection hN ht (le_rfl (a := q))).mono fun ω hω => by
    change longitudinalResidual D q ω -
      (Path.law D)[longitudinalResidual D q | Path.past D q] ω =
      longitudinalResidual D q ω at hω
    change _ = (0 : ℝ)
    linarith only [hω]

theorem longitudinal_pair_adapted_zero (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {g : Path.Point D → ℝ}
    (hg : StronglyMeasurable[Path.past D q] g) (hi : MemLp g 2 (Path.law D)) :
    (∫ ω, g ω * longitudinalResidual D q ω ∂Path.law D) = 0 := by
  let P := Path.law D
  let X := longitudinalResidual D q
  have hX : MemLp X 2 P := directionMemLp hN ht q q 2
  have hgX : Integrable (g*X) P := hi.integrable_mul hX
  have hc := condExp_mul_of_stronglyMeasurable_left hg hgX (hX.integrable (by norm_num))
  change (∫ ω, (g*X) ω ∂P) = _
  rw [← integral_condExp (Path.pastLe hN ht q)]
  calc
    _ = ∫ ω, g ω * P[X | Path.past D q] ω ∂P := integral_congr_ae hc
    _ = 0 := by
      rw [show (0:ℝ) = ∫ _ : Path.Point D, (0:ℝ) ∂P from (integral_zero ..).symm]
      apply integral_congr_ae
      filter_upwards [longitudinal_projection_zero hN ht q] with ω hω
      change P[X | Path.past D q] ω = 0 at hω
      rw [hω, mul_zero]

theorem centeredSelf_adapted (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) :
    StronglyMeasurable[Path.past D p] (fun ω : Path.Point D => centeredSelf D p ω) := by
  have hx := xAdapted hN ht p
  have hM : Measurable[Path.past D p] (fun ω =>
      ⟪Path.x D p ω, Path.x D p ω⟫_ℝ - expectedSelfOverlap D p) :=
    (hx.inner hx).sub_const _
  rw [show (fun ω : Path.Point D => centeredSelf D p ω) = _ from funext (centeredSelf_eq_inner D p)]
  exact hM.stronglyMeasurable

theorem earlierCenteredCovariance_zero (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpq : p ≤ q) :
    (∫ ω, centeredSelf D p ω * longitudinalResidual D q ω ∂Path.law D) = 0 :=
  longitudinal_pair_adapted_zero hN ht ((centeredSelf_adapted hN ht p).mono (Path.pastMono D hpq))
    (centeredSelf_memLp D p 2)

theorem earlierOld_endpoint_read (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpq : p ≤ q) :
    (∫ ω, (⟪Path.x D p ω, Path.spin D ω⟫_ℝ - expectedSelfOverlap D p) *
      longitudinalResidual D q ω ∂Path.law D) = residualCovariance D p q q := by
  have he (ω : Path.Point D) :
      ⟪Path.x D p ω, Path.spin D ω⟫_ℝ - expectedSelfOverlap D p =
        centeredSelf D p ω + longitudinalResidual D p ω := by
    rw [oldNewBranch_read, planted_eq_residual]
    ring
  have hq := directionMemLp hN ht q q 2
  simp_rw [he, add_mul]
  erw [integral_add ((centeredSelf_memLp D p 2).integrable_mul hq)
    ((directionMemLp hN ht p p 2).integrable_mul hq), earlierCenteredCovariance_zero hN ht hpq,
    zero_add, longitudinalCovariance hN ht hpq]

theorem earlierNew_endpoint_read (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpq : p ≤ q) (hqu : q ≤ u) :
    (∫ ω, (⟪Path.x D p ω, Path.x D u ω⟫_ℝ - expectedSelfOverlap D p) *
      longitudinalResidual D q ω ∂Path.law D) =
        residualCovariance D p q q - residualCovariance D p q u := by
  let P := Path.law D
  let Q := Path.past D u
  let X := longitudinalResidual D p
  let Y := longitudinalResidual D q
  let Z := P[X | Q]
  have hq : MemLp Y 2 P := directionMemLp hN ht q q 2
  have hp : MemLp X 2 P := directionMemLp hN ht p p 2
  have hz : MemLp Z 2 P := hp.condExp (by norm_num)
  let W := P[Y | Q]
  have hw : MemLp W 2 P := hq.condExp (by norm_num)
  have hzY : (∫ ω, Z ω * Y ω ∂P) = ∫ ω, Z ω * W ω ∂P :=
    (integral_condExp (Path.pastLe hN ht u) (f := Z*Y)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (hz.integrable_mul hq) (hq.integrable (by norm_num))))
  have hwX : (∫ ω, W ω * X ω ∂P) = ∫ ω, W ω * Z ω ∂P :=
    (integral_condExp (Path.pastLe hN ht u) (f := W*X)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (hw.integrable_mul hp) (hp.integrable (by norm_num))))
  have hproj : (∫ ω, Z ω * Y ω ∂P) =
      ∫ ω, X ω * P[Y | Q] ω ∂P := by
    calc
      _ = ∫ ω, Z ω * W ω ∂P := hzY
      _ = ∫ ω, W ω * Z ω ∂P := integral_congr_ae (.of_forall fun _ => mul_comm _ _)
      _ = ∫ ω, W ω * X ω ∂P := hwX.symm
      _ = _ := integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  calc
    _ = ∫ ω, (centeredSelf D p ω+Z ω)*Y ω ∂P := by
      apply integral_congr_ae
      filter_upwards [parallelBranch_read hN ht (hpq.trans hqu)] with ω he
      exact congrArg (· * Y ω) he
    _ = _ := by
      simp only [add_mul]
      erw [integral_add ((centeredSelf_memLp D p 2).integrable_mul hq) (hz.integrable_mul hq),
        earlierCenteredCovariance_zero hN ht hpq, zero_add, hproj,
        longitudinalProjectionCovariance hN ht hpq hqu]

end
end SKSharp.Thermal
