module
public import EnergyThermalSignedMoments
public import EnergyThermalMarkLift
public import HeatLowerPairPrices

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Path SKSharp.LowerFork
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 810000
set_option backward.isDefEq.respectTransparency false

theorem signedStageSupport_eventually {β η : ℝ} (hβ : 1 < β) (J : Core β) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.s = (radius n^4/b^10)/β →
        ∀ {d : ℕ}, Sides.Fits (radius n) d η →
        ∀ {χ : Measure ℝ}, χ ≤ volume → (∀ᵐ x ∂χ, x ∈ retainedRegion D J l L (radius n) η) →
        ∀ {u W : ℝ}, Sides.Stage (radius n) d u W →
        (χ.map (translatedMark u) ≤ ENNReal.ofReal C • freeMeasure D) ∧
        ∀ᵐ x ∂χ, translatedMark u x ∈ freeSupport D ∧ (translatedMark u x:ℝ) ∈ Icc J.a J.c := by
  obtain ⟨k,hk,hDen⟩ := signed_free_lower_density hβ J
  refine ⟨(k/2)⁻¹,inv_pos.mpr (half_pos hk),?_⟩
  filter_upwards [LowerChain.scheduled_floor_eventually hβ hk J.start,eventually_gt_atTop (0:ℕ)] with n hn hn₀
  intro b hb D ι l B M L δ R dsg s hf hFloor d hFit χ hχ hSupp u W hStage
  have hr := radius_pos hn₀
  obtain ⟨hw,hu,hWu,_⟩ := hStage.admissible hr hFit
  have hkD : D.s ≤ k*J.a := hFloor.symm ▸ hn b hb
  have hd := hDen dsg hf hkD (le_refl (a:=J.a)) J.width.le (le_refl (a:=J.c))
  have hS : ∀ᵐ x ∂χ, x+u ∈ Ioo J.a J.c := hSupp.mono fun x hx => by
    have h := translatedMark_support hη hx hu (hr.trans_le hw) hWu
    exact ⟨by linarith only [h.1,hη],by linarith only [h.2,hη]⟩
  have hm := translatedMark_length hχ J.start.le (J.interior.trans J.top.2).le (hS.mono fun _ h =>
    Ioo_subset_Ioc_self h)
  have hm' : (χ.map (translatedMark u)).map (Subtype.val : Level → ℝ) ≤ volume.restrict (Ioc J.a J.c) := by
    rwa [Measure.map_map measurable_subtype_coe (translatedMark_measurable u)]
  refine ⟨free_dom_of_lower_density (half_pos hk) hm' hd,hS.mono ?_⟩
  intro x hx
  have he := translatedMark_val ⟨J.start.le.trans hx.1.le,hx.2.le.trans (J.interior.trans J.top.2).le⟩
  have hx' : (translatedMark u x:ℝ) ∈ Ioo J.a J.c := he.symm ▸ hx
  exact ⟨SKSharp.Heat.CompactRow.support_of_free_density D (half_pos hk) hd _ hx',Ioo_subset_Icc_self hx'⟩

end
end SKSharp.Energy
