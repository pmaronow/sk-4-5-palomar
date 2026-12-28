module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open Filter MeasureTheory Set SKUpper SKSharp.Heat.Placement

private theorem singleton_subset_of_mem {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    [a] ⊆ l := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

public theorem MixedOuter : SKSharp.EL.MixedOuterStatement := by
  unfold SKSharp.EL.MixedOuterStatement
  intro s r hv hmeas hbd η hη A D hA hD hf
  obtain ⟨b, hb0, hb⟩ := hbd
  have hA0 : (0:ℝ) ≤ A := by linarith
  have hApos : (0:ℝ) < A := by linarith
  have hAne : A ≠ 0 := hApos.ne'
  have hfin : IsFiniteMeasure (freeMeasure s.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hsub : (freeMeasure s.D).real univ ≤ 1 :=
    SKSharp.Moving.subprob (D := s.D) le_rfl
  have hL : ([r.birth] : List Level) ⊆ r.path.freeSlots :=
    singleton_subset_of_mem hv.mem
  have hnd1 : ([r.birth] : List Level).Nodup := by simp

  have hP : ∀ τ : Times, SKSharp.Moving.Majorant η
      (fun x => |integrateSlots (freeMeasure s.D)
        (fun γ => Function.uncurry (r.panel s) (x, γ)) [r.birth] τ|) (A * D) := by
    intro τ
    obtain ⟨f, hfeq, hfP⟩ := hf τ
    have hfeq' : ∀ x : Level, integrateSlots (freeMeasure s.D)
        (fun γ => Function.uncurry (r.panel s) (x, γ)) [r.birth] τ = A * f x :=
      fun x => hfeq x
    have hG : Measurable (fun x : Level => integrateSlots (freeMeasure s.D)
        (fun γ => Function.uncurry (r.panel s) (x, γ)) [r.birth] τ) := by
      have hc : Measurable (fun x : Level => ((x, τ) : Level × Times)) :=
        measurable_id.prodMk measurable_const
      exact (measurable_integrateSlots_family (freeMeasure s.D) [r.birth]
        (Function.uncurry (r.panel s)) hmeas).comp hc
    have hfm : Measurable f := by
      have hfe : (fun x : Level => A⁻¹ * integrateSlots (freeMeasure s.D)
          (fun γ => Function.uncurry (r.panel s) (x, γ)) [r.birth] τ) = f := by
        funext x
        rw [hfeq' x, inv_mul_cancel_left₀ hAne]
      rw [← hfe]
      exact hG.const_mul A⁻¹
    have hPaid : Integrable f η ∧ (∫ q, |f q| ∂η) ≤ D := hfP hfm.aestronglyMeasurable
    unfold SKSharp.Moving.Majorant
    refine ⟨fun x => A * |f x|, hPaid.1.abs.const_mul A, ?_, ?_⟩
    · show ∫ z, A * |f z| ∂η ≤ A * D
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hPaid.2 hA0
    · refine Filter.Eventually.of_forall fun x => ⟨mul_nonneg hA0 (abs_nonneg _), ?_⟩
      show |integrateSlots (freeMeasure s.D)
          (fun γ => Function.uncurry (r.panel s) (x, γ)) [r.birth] τ| ≤ A * |f x|
      rw [hfeq' x, abs_mul, abs_of_nonneg hA0]

  have hmain : (∫ x, |integrateSlots (freeMeasure s.D)
      (fun γ => Function.uncurry (r.panel s) (x, γ)) r.path.freeSlots id| ∂η) ≤ A * D :=
    integrateSlots_inner_price hsub hmeas hb0 (fun z => hb z.1 z.2)
      hv.nodup hnd1 hL id hP

  have hvm : Measurable (fun x : Level => integrateSlots (freeMeasure s.D)
      (fun γ => Function.uncurry (r.panel s) (x, γ)) r.path.freeSlots id) := by
    have hc : Measurable (fun x : Level => ((x, id) : Level × Times)) :=
      measurable_id.prodMk measurable_const
    exact (measurable_integrateSlots_family (freeMeasure s.D) r.path.freeSlots
      (Function.uncurry (r.panel s)) hmeas).comp hc
  have hvb : ∀ x : Level, ‖integrateSlots (freeMeasure s.D)
      (fun γ => Function.uncurry (r.panel s) (x, γ)) r.path.freeSlots id‖ ≤
        (freeMeasure s.D).real univ ^ r.path.freeSlots.length * b :=
    fun x => integrateSlots_norm_le (freeMeasure s.D) r.path.freeSlots
      (fun γ => Function.uncurry (r.panel s) (x, γ)) hb0 (fun τ => hb x τ) id
  unfold SKSharp.EL.Paid
  refine ⟨Integrable.of_bound hvm.aestronglyMeasurable _ (Filter.Eventually.of_forall hvb), ?_⟩
  exact hmain

end SKSharp.EarlyLong.Proofs
