module
public import SX.Mid.Statements.Geometry

@[expose] public section

open Filter MeasureTheory SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

theorem midGeneration_of_parts (bands : MidBandStatement)
    (cones : MidConeStatement) : MidGenerationStatement := by
  intro β hβ K
  have hf := K.positive.2.2.1
  obtain ⟨R₁, hR₁, estimate⟩ := cones β K.far hβ hf
  refine ⟨R₁, hR₁, ?_⟩
  intro R hR D hDB hFive hLate Creg C Δ hreg trial cmp i hi
  obtain ⟨hv, cut⟩ := trial.band i hi
  have band := bands D i K.far Creg hf hreg trial.physical cut
  refine ⟨band, ?_⟩
  intro A H B S η Cv hCv F j hj π geo
  have cone := estimate R hR D i Creg hDB hLate hv.2 trial.physical band π geo.finite geo.later
  have src : LongSource K D hDB i η S (3*K.far+1) H :=
    Or.inr ⟨hFive, hLate, rfl, rfl, rfl, rfl⟩
  have hQ : 0 ≤ 3*K.far+1 := add_nonneg (mul_nonneg (by norm_num) hf.le) zero_le_one
  have hfloor : D.s = scheduledFloor D.N β := by
    rw [← hDB]
    exact trial.physical.floor_eq
  exact ⟨cone.integrals, {
    time := trial.physical.time
    floor_eq := hfloor
    clock := trial.physical.clock
    mass := trial.physical.mass
    scales := ⟨trial.log_le, hv⟩
    comparison := ⟨cmp.defect, Δ, cmp.moment, cmp.floor, cmp.width⟩
    band := band.survivor.band
    generation := ⟨S, 3*K.far+1, H, Cv, j, src, hQ, le_rfl, hCv, hj,
      band.survivor.supported, band.survivor.point, rfl, geo⟩
    cone := cone.bound
  }⟩

theorem midUniformGeometry_of_parts (trials : MidPreparedTrialStatement)
    (generations : MidGenerationStatement) : MidUniformGeometryStatement := by
  intro β hβ K
  obtain ⟨Creg, C, d, R₀, hreg, _, _, hR₀, ready⟩ := trials β hβ K
  obtain ⟨R₁, _, build⟩ := generations β hβ K
  let R := max R₀ R₁
  refine ⟨Creg, R, hreg, hR₀.trans (le_max_left _ _), ?_⟩
  filter_upwards [ready] with n hn
  intro D hN hDB hFive hLate i hi
  subst n
  obtain ⟨trial, cmp⟩ := hn D rfl hDB hFive hLate
  exact ⟨trial.physical.regular i, build R (le_max_right _ _) D hDB hFive hLate Creg C
    (comparisonWidth D .middle d d) hreg trial (cmp R (le_max_left _ _)) i hi⟩

theorem midPreparation_of_uniform (uniform : MidUniformGeometryStatement) :
    MidPreparationStatement := by
  intro β hβ K Cv hCv
  obtain ⟨_, R, _, hR, ready⟩ := uniform β hβ K
  refine ⟨R, hR, ?_⟩
  filter_upwards [ready] with n hn
  intro D hN hDB hFive hLate A r H B i hi S η F j hj geo
  subst n
  exact ((hn D rfl hDB hFive hLate i hi).2.rows Cv hCv j hj geo).2

end
end SKSharp
