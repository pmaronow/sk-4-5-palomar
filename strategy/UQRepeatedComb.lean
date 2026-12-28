module
public import UQExteriorPanel

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

variable {O Z : Type} [Fintype O] [MeasurableSpace Z] {k n : ℕ}
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)}
  {R : Route (Name O)} {i j : ℕ} {r s : Fin k} {x y : Name O}
  {q p : Level} {a₀ b₀ : O} {bs : Observations (Name O)} {l₀ : List (Name O × Level)}
  {χ : Measure Z} [IsFiniteMeasure χ] {t : Z → Level} {Ξ : Z → Times}
  {g : Z → (O → Configuration n) → ℝ}

theorem pairMovement_repeated_exterior_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (Q : CompactRow n)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R ∈ routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y)
    (hSame : exteriorDeparture 0 S x = exteriorDeparture 0 S y)
    (hFree : exteriorDeparture 0 S x ∈ R.freeSlots)
    (g : Z → (O → Configuration D.N) → ℝ) (U : Finset O)
    {L K H B : ℝ} (hL : 0 ≤ L) (hg : ∀ x v, |g x v| ≤ L)
    (hgm : ∀ z, Measurable (fun x => g x z)) (hK : 0 ≤ K)
    (hBound : ∀ γ, |panelCoefficient D Q a₀ b₀ {i,j} R γ| ≤ K)
    (hTm : Measurable t) (hΞ : Measurable Ξ)
    (hPrior : ∀ᵐ x ∂χ, Ξ x p ≤ t x ∧ PriorTest a₀ b₀ U (g x))
    (hH : 0 ≤ H) (hCross : ∀ a : Level, χ.real {x | Ξ x p < a ∧ a ≤ t x} ≤ H)
    (hThermal : (∫ z, physicalThermalSquare D z ∂freeMeasure D) ≤ B) (τ : Times) :
    (∫ x, |integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x))
        R.freeSlots (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) τ)| ∂χ) ≤ K*L*H*B := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let A := historyTree a₀ b₀ p bs
  let z := exteriorDeparture 0 S x
  have hp : p ∈ A.forkNodes := history_pivot
  have hzp : p ≠ z := fun eq => freeSlots_disjoint H₀.fresh hR hFree
    (Finset.mem_insert_of_mem ((congrArg (fun y => y ∈ A.forkNodes) eq).mp hp))
  have hSlot : [z] ⊆ R.freeSlots := by
    intro a ha
    have ha' := List.mem_singleton.mp ha
    exact ha'.symm ▸ hFree
  refine pairMovement_root_price D ht Q a₀ b₀ hL hg hgm H₀.fresh hR (H₀.route_top hR) i j p
    hTm hΞ (List.nodup_singleton z) hSlot τ ?_
  intro σ
  let γ (w : Z × Level) := Function.update (rootPanelAt q A (Ξ w.1) σ) z w.2
  let F (w : Z × Level) := pairMovement D ht Q a₀ b₀ (g w.1) R i j p (t w.1) (γ w)
  have hBase : Measurable (fun w : Z × Level => rootPanelAt q A (Ξ w.1) σ) := by
    exact (panelAt_measurable A Ξ hΞ).comp (measurable_fst.prodMk
      (measurable_const (a := Function.update σ q 0)))
  have hγ : Measurable γ := (measurable_update' (a := z)).comp (hBase.prodMk measurable_snd)
  have hFm : Measurable F := (pairMovement_measurable D ht Q a₀ b₀ hgm R i j p hTm measurable_snd).comp
    (measurable_fst.prodMk hγ)
  obtain ⟨C,hC,hFc⟩ := pairMovement_bound D ht Q a₀ b₀ hL hg hR i j p
  have hFi : Integrable F (χ.prod ν) :=
    Integrable.of_bound hFm.aestronglyMeasurable C (.of_forall fun w => hFc w.1 (t w.1) (γ w))
  have hγp (w : Z × Level) : γ w p = Ξ w.1 p := by
    unfold γ
    rw [Function.update_of_ne hzp]
    exact panelAt_of_mem A _ _ hp
  have hγz (w : Z × Level) : γ w z = w.2 := Function.update_self ..
  have hFor (w : Level) :
      (∫ v, |F (v,w)| ∂χ) ≤ (K*L)*H*physicalThermalSquare D w := by
    have hP : Measurable (fun v : Z => Ξ v p) := (measurable_pi_apply p).comp hΞ
    apply (repeated_exterior_majorant χ D hN ht w hP hTm hH (mul_nonneg hK hL) hCross
      (F := fun v => |F (v,w)|) ?_).bound (.of_forall fun _ => abs_nonneg _)
    filter_upwards [hPrior] with v hv
    have hTest := hv.2.side D (H₀.exterior D hf hv.2 (γ (v,w)))
    have hPrice := pairMovement_exterior_repeated_price D hN ht Q a₀ b₀ hf hp (γ (v,w))
      ((hγp (v,w)).trans_le hv.1) (g v) hTest hL (hg v) hrs he hl hSame hK (hBound _)
    simpa only [F,hγp,hγz,z] using hPrice
  have hAbsI := hFi.abs.integral_prod_left
  refine ⟨fun v => ∫ w, |F (v,w)| ∂ν,hAbsI,?_,?_⟩
  · rw [integral_integral_swap hFi.abs]
    have hTi := (Energy.physicalThermalSquare_integrable D hN ht ν).const_mul ((K*L)*H)
    refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      hTi (.of_forall hFor)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hThermal (mul_nonneg (mul_nonneg hK hL) hH)
  · exact .of_forall fun v => ⟨integral_nonneg fun _ => abs_nonneg _,abs_integral_le_integral_abs⟩

end
end SKSharp.Heat.Sites
