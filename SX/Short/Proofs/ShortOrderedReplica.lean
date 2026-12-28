module
public import SX.Short.Statements.OrderedBase
public import UPhysicalRoot
public import UpperSharp
public import LowerReplicaMoments

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set SKUpper

private theorem sop_rep_eq (D : SKUpper.Trial) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    SKSharp.Path.replicaMoment D q 1 2 = SKSharp.replicaVariance D q := by
  rw [← SKSharp.replica_centered_second D hρ q]
  unfold SKSharp.Path.replicaMoment
  congr 1
  funext z
  simp [SKUpper.centeredOverlap, sq_abs]

private theorem sop_integrable (D : SKUpper.Trial) (hρ : 0 < D.ρ) :
    Integrable (fun z => SKSharp.Path.replicaMoment D z 1 2) (SKUpper.freeMeasure D) :=
  (SKSharp.replicaVariance_integrable D hρ).congr
    (Eventually.of_forall fun q => (sop_rep_eq D hρ q).symm)

private theorem sop_second_le (D : SKUpper.Trial) (hρ : 0 < D.ρ) :
    (∫ q, SKSharp.Path.replicaMoment D q 1 2 ∂SKUpper.freeMeasure D) ≤ SKUpper.defect D := by
  have e : (∫ q, SKSharp.Path.replicaMoment D q 1 2 ∂SKUpper.freeMeasure D)
      = ∫ q, SKSharp.replicaVariance D q ∂SKUpper.freeMeasure D :=
    integral_congr_ae (Eventually.of_forall fun q => sop_rep_eq D hρ q)
  rw [e]
  exact SKSharp.replicaVariance_integral_le_defect D hρ

private theorem sop_alg (t ρ A δ C : ℝ) (ht : 0 < t) (hA : 0 < A) (hρA : ρ = A * t ^ 2)
    (h : ρ * δ ≤ C * (t ^ 4 * A ^ (1/3:ℝ))) :
    δ ≤ C * t ^ 2 * A ^ (-(2/3:ℝ)) := by
  have hsplit : A ^ (1/3:ℝ) = A * A ^ (-(2/3:ℝ)) := by
    conv_lhs => rw [show (1/3:ℝ) = 1 + -(2/3) by norm_num]
    rw [Real.rpow_add hA, Real.rpow_one]
  have h1 : A * (t ^ 2 * δ) ≤ A * (C * t ^ 4 * A ^ (-(2/3:ℝ))) := by
    calc A * (t ^ 2 * δ) = ρ * δ := by rw [hρA]; ring
      _ ≤ C * (t ^ 4 * A ^ (1/3:ℝ)) := h
      _ = A * (C * t ^ 4 * A ^ (-(2/3:ℝ))) := by rw [hsplit]; ring
  have h2 : t ^ 2 * δ ≤ C * t ^ 4 * A ^ (-(2/3:ℝ)) := le_of_mul_le_mul_left h1 hA
  have h3 : t ^ 2 * δ ≤ t ^ 2 * (C * t ^ 2 * A ^ (-(2/3:ℝ))) := by
    calc t ^ 2 * δ ≤ C * t ^ 4 * A ^ (-(2/3:ℝ)) := h2
      _ = t ^ 2 * (C * t ^ 2 * A ^ (-(2/3:ℝ))) := by ring
  exact le_of_mul_le_mul_left h3 (pow_pos ht 2)

public theorem ShortOrderedReplica : SKSharp.ShortOrderedReplicaStatement := by
  unfold SKSharp.ShortOrderedReplicaStatement SKSharp.ShortOrderedAlong
  intro s
  obtain ⟨C, _hC, hcoarse⟩ := SKSharp.middleCoarseDefect s.beta
  filter_upwards [eventually_ge_atTop ⌈C⌉₊] with k hk
  have hCk : C ≤ (k:ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr hk)
  filter_upwards [hcoarse] with n hn
  intro d _hAk
  have hD : 0 < d.x.D.ρ := d.f.ht.1
  have htime := d.x.time
  unfold SKUpper.AtTimeSumNode at htime
  obtain ⟨hNO, -, hρO, -⟩ := htime
  have e : d.x.D.N = n := hNO
  have e2 : d.x.D.ρ = d.x.ρ := hρO
  have hn0 : 0 < n := by have := d.x.size; omega
  have ht : (0:ℝ) < (n:ℝ) ^ (-(1/5:ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _
  have hH : SKUpper.hardStart n = ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2 := rfl
  have hP : SKUpper.pressureBudget n = ((n:ℝ) ^ (-(1/5:ℝ))) ^ 4 := rfl
  have hr : d.x.r = (n:ℝ) ^ (-(1/5:ℝ)) := congrArg SKSharp.radius e
  have hA2 : d.x.A = d.x.ρ / SKUpper.hardStart n := by
    show d.x.D.ρ / SKUpper.hardStart d.x.D.N = _
    rw [e, e2]
  have hρpos : 0 < d.x.ρ := e2 ▸ hD
  have hlt : d.x.ρ < 1 := by linarith [d.x.ht]
  have hb := hn d.x.ρ d.x.hρ hlt d.x.O d.x.time d.x.ordinary d.x.μ d.x.penalty
  rw [hH, hP] at hb
  have hSec := sop_second_le d.x.D hD
  have hρA : d.x.ρ = d.x.ρ / ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2 * ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2 := by
    field_simp
  have hD₂ := hSec.trans (sop_alg ((n:ℝ) ^ (-(1/5:ℝ))) d.x.ρ (d.x.ρ / ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2)
    (SKUpper.defect d.x.D) C ht (div_pos hρpos (pow_pos ht 2)) hρA hb)
  refine ⟨sop_integrable d.x.D hD, ?_⟩
  rw [hr, hA2]
  have hX : 0 ≤ (d.x.ρ / ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2) ^ (-(2/3:ℝ)) :=
    Real.rpow_nonneg (div_nonneg hρpos.le (pow_nonneg ht.le 2)) _
  calc _ ≤ C * ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2 * (d.x.ρ / ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2) ^ (-(2/3:ℝ)) := hD₂
    _ ≤ (k:ℝ) * ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2 * (d.x.ρ / ((n:ℝ) ^ (-(1/5:ℝ))) ^ 2) ^ (-(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCk (sq_nonneg _)) hX

end SKSharp.Short.Proofs
