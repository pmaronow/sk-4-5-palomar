module
public import HeatCubicPairSlide

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Cubic
noncomputable section

def cellPairMeasure (a b : ℝ) : Measure (ℝ×ℝ) :=
  ENNReal.ofReal ((b-a)⁻¹) • ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))

theorem cellPair_integral {a b : ℝ} (h : a<b) (F : ℝ×ℝ→ℝ)
    (hF : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))) :
    (∫ z,F z ∂cellPairMeasure a b)=(b-a)⁻¹*∫ x in Ioc a b,∫ y in Ioc a b,F (x,y) := by
  rw [cellPairMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,integral_prod F hF]

theorem finite_monotone_increments (F : ℝ→ℝ) (hF : Monotone F)
    (l : List (ℝ×ℝ)) (hl : l.Pairwise (fun a b => a.2≤b.1))
    (u v : ℝ) (huv : u≤v) (h : ∀ w∈l,u≤w.1 ∧ w.1≤w.2 ∧ w.2≤v) :
    (l.map (fun w => F w.2-F w.1)).sum≤F v-F u := by
  induction l generalizing u with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact sub_nonneg.mpr (hF huv)
  | cons w l ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hl
    obtain ⟨hu,h₀,hv⟩ := h w List.mem_cons_self
    have e := ih h₂ w.2 hv (fun z hz => ⟨h₁ z hz,(h z (List.mem_cons_of_mem _ hz)).2⟩)
    simp only [List.map_cons,List.sum_cons]
    linarith only [e,hF hu]

theorem cellEnergy_normalized {a b H : ℝ} (hab : a<b) (hH : b-a≤H) {F : ℝ→ℝ} (hF : Monotone F) :
    (∫ z,F (max z.1 z.2)-F (min z.1 z.2) ∂cellPairMeasure a b)≤H*(F b-F a) := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hBound : ∀ᵐ z ∂ν.prod ν, ‖F (max z.1 z.2)-F (min z.1 z.2)‖≤F b-F a := by
    have hν : ∀ᵐ x ∂ν,x∈Ioc a b := ae_restrict_mem measurableSet_Ioc
    have hRect : ∀ᵐ z : ℝ×ℝ ∂ν.prod ν,z.1∈Ioc a b ∧ z.2∈Ioc a b := by
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (hν.mono fun x hx => hν.mono fun y hy => ⟨hx,hy⟩)
    filter_upwards [hRect] with z hz
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hF min_le_max))]
    exact sub_le_sub (hF (max_le hz.1.2 hz.2.2)) (hF (le_min hz.1.1.le hz.2.1.le))
  have hM : Measurable (fun z : ℝ×ℝ => F (max z.1 z.2)-F (min z.1 z.2)) :=
    (hF.measurable.comp (measurable_fst.max measurable_snd)).sub (hF.measurable.comp (measurable_fst.min measurable_snd))
  have hI : Integrable (fun z : ℝ×ℝ => F (max z.1 z.2)-F (min z.1 z.2)) (ν.prod ν) :=
    Integrable.of_bound hM.aestronglyMeasurable _ hBound
  rw [cellPair_integral hab _ hI]
  refine (mul_le_mul_of_nonneg_left (intervalEnergy_average hab.le hF) (by positivity)).trans ?_
  rw [show (b-a)⁻¹*((b-a)^2*(F b-F a))=(b-a)*(F b-F a) by
    field_simp [sub_ne_zero.mpr hab.ne']]
  exact mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr (hF hab.le))

theorem cellPair_energy_family (F : ℝ→ℝ) (hF : Monotone F)
    (L : List (ℝ×ℝ)) (hL : L.Pairwise (fun a b => a.2≤b.1))
    (u v H : ℝ) (huv : u≤v) (hH : 0≤H)
    (h : ∀ w∈L,u≤w.1 ∧ w.1<w.2 ∧ w.2≤v ∧ w.2-w.1≤H) :
    (L.map (fun w => ∫ z,F (max z.1 z.2)-F (min z.1 z.2) ∂cellPairMeasure w.1 w.2)).sum≤H*(F v-F u) := by
  calc
    _ ≤ (L.map (fun w => H*(F w.2-F w.1))).sum := by
      have e : ∀ w∈L,(∫ z,F (max z.1 z.2)-F (min z.1 z.2) ∂cellPairMeasure w.1 w.2)≤
          H*(F w.2-F w.1) := fun w hw => cellEnergy_normalized (h w hw).2.1 (h w hw).2.2.2 hF
      clear hL h
      induction L with
      | nil => simp only [List.map_nil,List.sum_nil,le_rfl]
      | cons w L ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (e w List.mem_cons_self) (ih fun z hz => e z (List.mem_cons_of_mem _ hz))
    _ = H*((L.map (fun w => F w.2-F w.1)).sum) := by
      clear hL h
      induction L with
      | nil => simp only [List.map_nil,List.sum_nil,mul_zero]
      | cons w L ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
    _ ≤ H*(F v-F u) :=
      mul_le_mul_of_nonneg_left (finite_monotone_increments F hF L hL u v huv
        (fun z hz => ⟨(h z hz).1,(h z hz).2.1.le,(h z hz).2.2.1⟩)) hH

end
end SKSharp.Heat.Cubic
