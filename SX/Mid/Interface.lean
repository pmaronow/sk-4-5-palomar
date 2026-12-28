module
public import SX.Long.Interface

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

def MidStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β,
    NativeHighNearVarianceOn β K lateNativeTime

def MidRowsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β,
    ∀ Cv : ℝ, 0 < Cv → ∃ C k : ℝ, 0 ≤ C ∧ NativeLongRowsOn K Cv C k lateNativeTime

def MidPreparationStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∀ Cv : ℝ, 0 < Cv →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (D : Trial), D.N = n → ∀ hDB : D.β = β, SectionFive D (hDB.symm ▸ K) .middle →
      lateNativeTime D →
      let A := D.ρ/hardStart n
      let r := radius n
      let H := rankWidth r A
      let B := r*A^(49/50:ℝ)
      ∀ i ∈ nativeHighBandIndices D A,
        let S := nativeLongKeep D i K.far
        let η := (freeMeasure D).restrict S
        let F := actualCurvaturePairCell D i S (3*K.far+1) K.far Cv H H B
        ∀ j < recoveryDepth A,
          ActualOrderedGeometry D η S H H B (orderedGeneration η F j) →
          LongGeometry K D hDB i R η (orderedGeneration η F j)

theorem midRows_of_geometry (long : LongStatement)
    (prep : MidPreparationStatement) : MidRowsStatement := by
  intro β hβ K Cv hv
  obtain ⟨R,hR,ready⟩ := prep β hβ K Cv hv
  obtain ⟨C,k,hC,prices⟩ := long β hβ K R hR
  refine ⟨C,k,hC,?_⟩
  unfold NativeLongRowsOn
  filter_upwards [ready, prices] with n hReady hPrices
  intro D hN hDB hFive hTime A r H B i hi S η F j hj hGeom
  subst n
  exact hPrices D rfl hDB i η (orderedGeneration η F j)
    (hReady D rfl hDB hFive hTime i hi j hj hGeom)

theorem mid_of_rows (rows : MidRowsStatement) : MidStatement :=
  fun β hβ K => nativeMiddleNear_of_late_long_rows hβ K (rows β hβ K)

theorem mid_of_geometry (long : LongStatement)
    (prep : MidPreparationStatement) : MidStatement :=
  mid_of_rows (midRows_of_geometry long prep)

end
end SKSharp
