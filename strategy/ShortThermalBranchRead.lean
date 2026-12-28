module
public import ShortThermalReassembly

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable {D : Trial} {p q t u : Level}

theorem centeredSelf_eq_inner (D : Trial) (q : Level) (ω : Path.Point D) :
    centeredSelf D q ω = ⟪Path.x D q ω,Path.x D q ω⟫_ℝ-expectedSelfOverlap D q := by
  rw [real_inner_self_eq_norm_sq]
  have hN : (Real.sqrt (D.N:ℝ))^2 = (D.N:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  change ‖spinMean D q ω.1‖^2/(D.N:ℝ)-expectedSelfOverlap D q =
    ‖(Real.sqrt (D.N:ℝ))⁻¹ • spinMean D q ω.1‖^2 - expectedSelfOverlap D q
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, hN]
  ring

theorem oldNewBranch_read (D : Trial) (q : Level) (ω : Path.Point D) :
    ⟪Path.x D q ω,Path.spin D ω⟫_ℝ-expectedSelfOverlap D q =
      planted D q ω-longitudinalResidual D q ω := by
  rw [planted_eq_residual, centeredSelf_eq_inner]
  unfold longitudinalResidual direction Path.residual
  rw [inner_sub_right]
  ring

theorem parallelBranch_read (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hqu : q ≤ u) :
    (fun ω => ⟪Path.x D q ω,Path.x D u ω⟫_ℝ-expectedSelfOverlap D q) =ᵐ[Path.law D]
      fun ω => centeredSelf D q ω + (Path.law D)[longitudinalResidual D q | Path.past D u] ω := by
  filter_upwards [directionProjection hN ht hqu] with ω hω
  rw [centeredSelf_eq_inner]
  change ⟪Path.x D q ω,Path.spin D ω - Path.x D q ω⟫_ℝ-
    (Path.law D)[longitudinalResidual D q | Path.past D u] ω =
      ⟪Path.x D q ω,Path.spin D ω-Path.x D u ω⟫_ℝ at hω
  simp only [inner_sub_right] at hω
  linarith only [hω]

theorem commonTwig_read (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (htq : t ≤ q) :
    (∫ ω, (Path.law D)[longitudinalResidual D p | Path.past D t] ω * centeredSelf D q ω
      ∂Path.law D) =
    ∫ ω, (Path.law D)[longitudinalResidual D p | Path.past D t] ω * planted D q ω
      ∂Path.law D := by
  let P := Path.law D
  let Z := P[longitudinalResidual D p | Path.past D t]
  let X := longitudinalResidual D q
  have hZ : MemLp Z 2 P := (directionMemLp hN ht p p 2).condExp (by norm_num)
  have hX : MemLp X 2 P := directionMemLp hN ht q q 2
  have hZa : StronglyMeasurable[Path.past D q] Z :=
    stronglyMeasurable_condExp.mono (Path.pastMono D htq)
  have hXi : Integrable X P := hX.integrable (by norm_num)
  have hZX : Integrable (Z*X) P := hZ.integrable_mul hX
  have hz := condExp_mul_of_stronglyMeasurable_left hZa hZX hXi
  have hx : P[X | Path.past D q] =ᵐ[P] 0 :=
    (directionProjection hN ht (le_refl (a := q))).mono fun ω hω => by
      change X ω - P[X | Path.past D q] ω = X ω at hω
      change P[X | Path.past D q] ω = (0 : ℝ)
      linarith only [hω]
  have hi : (∫ ω, Z ω * X ω ∂P) = 0 := by
    change (∫ ω, (Z*X) ω ∂P) = _
    rw [← integral_condExp (Path.pastLe hN ht q)]
    calc
      _ = ∫ ω, Z ω * P[X|Path.past D q] ω ∂P := integral_congr_ae hz
      _ = _ := by
        rw [show (0:ℝ) = ∫ _ : Path.Point D, (0:ℝ) ∂P from (integral_zero ..).symm]
        apply integral_congr_ae
        filter_upwards [hx] with ω hω
        change P[X|Path.past D q] ω = 0 at hω
        rw [hω, mul_zero]
  have hJ (ω : Path.Point D) : Z ω*planted D q ω =
      Z ω*centeredSelf D q ω+2*(Z ω*X ω) := by
    rw [planted_eq_residual]
    change Z ω*(centeredSelf D q ω+2*X ω) = _
    ring
  have hB : Integrable (fun ω : Path.Point D => Z ω*centeredSelf D q ω) P :=
    hZ.integrable_mul (centeredSelf_memLp D q 2)
  have hZX' : Integrable (fun ω => Z ω * X ω) P := hZX
  change (∫ ω, Z ω*centeredSelf D q ω ∂P) = ∫ ω, Z ω*planted D q ω ∂P
  simp_rw [hJ]
  rw [integral_add hB (hZX'.const_mul 2), integral_const_mul, hi, mul_zero, add_zero]

end
end SKSharp.Thermal
