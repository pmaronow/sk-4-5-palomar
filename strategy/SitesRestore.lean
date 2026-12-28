module
public import SitesCharges

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

theorem finite_bound {Y : Type} [Finite Y] (f : Y → ℝ) : ∃ C ≥ 0, ∀ y, |f y| ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun y => |f y|)).bddAbove
  exact ⟨max 0 C,le_max_left _ _,fun y => (hC (mem_range_self y)).trans (le_max_right _ _)⟩

theorem Admissible.mul {f g : CompactTree X → ℝ} (hf : Admissible f) (hg : Admissible g) :
    Admissible (fun t => f t * g t) := by
  obtain ⟨C,hC,hf'⟩ := hf.bdd
  obtain ⟨E,hE,hg'⟩ := hg.bdd
  exact ⟨fun t => (hf.meas t).mul (hg.meas t),C*E,mul_nonneg hC hE,
    fun t => (norm_mul_le _ _).trans (mul_le_mul (hf' _) (hg' _) (norm_nonneg _) hC)⟩

theorem Admissible.endpoint (D : AnisotropicSpinModel n) (a : ℝ)
    (φ : ClockLevel → ClockLevel) (hm : Monotone φ) (h0 : φ 0 = 0) (hφ : Continuous φ)
    (F : EndpointObservable n X) (hcont : ∀ t σ, Continuous (fun q => F t q σ))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t q σ, |F t q σ| ≤ C) :
    Admissible (endpointValue D μ a φ F) := by
  constructor
  · intro t
    let _ := clockSecondCountable t
    let _ := clockBorel t
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro q
    exact endpointValue_tendsto D a tendsto_const_nhds hm h0 hφ (fun _ => F) F t
      ((clockTendsto_iff t _ _).mpr tendsto_id) (fun σ => (hcont t σ).continuousAt.tendsto)
  · refine ⟨C,hC,fun t => ?_⟩
    unfold endpointValue
    let _ := spinLaw_probability D μ a (shapeOf t).1 (mapClocks φ _ (CompactShape.clip 0 _ (shapeOf t).2))
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := spinLaw D μ a (shapeOf t).1 (mapClocks φ _ (CompactShape.clip 0 _ (shapeOf t).2)))
      (f := F (shapeOf t).1 (shapeOf t).2)
      (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hb _ _ σ)

def restored (G : (O → Configuration (n+1)) → ℝ) (A : Labels) : CompactTree (Name O) → ℝ :=
  endpointValue Q.physicalModel μ Q.floor id
    (fun t q σ => compactRestPart Q.alpha Q.center G A (CompactShape.realize t q) (readName t σ))

variable [Fintype O]

lemma restored_admissible (G : (O → Configuration (n+1)) → ℝ) (A : Labels) :
    Admissible (restored Q μ G A) := by
  obtain ⟨C,hC,hG⟩ := finite_bound G
  have hR := zero_le_one.trans (restoreRate_ge Q)
  apply Admissible.endpoint μ _ _ _ monotone_id rfl continuous_id _
    _ (mul_nonneg hC (pow_nonneg hR A.card))
  · intro t q σ
    unfold compactRestPart
    rw [abs_mul,Finset.abs_prod,← Finset.prod_const]
    exact mul_le_mul (hG _) (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => abs_restored Q i _ _)) (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hC
  · intro t σ
    unfold compactRestPart
    exact continuous_const.mul (continuous_finsetProd _ (fun i _ =>
      continuous_compactRestPair Q.center_continuous Q.alpha i t _))

lemma rest_admissible (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hL : ∀ w, |L w| ≤ 1) (A : Labels) :
    Admissible (Q.W μ F L false A ∅) := by
  obtain ⟨C,hC,hF⟩ := finite_bound F
  exact Admissible.endpoint μ _ _ _ monotone_id rfl continuous_id _
    (continuous_fullObservable Q.alpha Q.center_continuous F L false A ∅)
    (mul_nonneg (mul_nonneg hC zero_le_one) (pow_nonneg Q.scalarRate_pos.le A.card))
    (Q.abs_fullObservable F L hC le_rfl hF hL false A ∅)

end
end SKSharp.Heat.Sites
