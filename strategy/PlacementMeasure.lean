module
public import PlacementStep

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

structure Regular (F : Times → ℝ) : Prop where
  meas : Measurable F
  bound : ∃ C : ℝ, 0≤C ∧ ∀ σ, ‖F σ‖≤C

theorem Regular.zero : Regular (fun _ => 0) := ⟨measurable_const,0,le_rfl,fun _ => (le_of_eq norm_zero)⟩

theorem Regular.add (h : Regular F) (g : Regular G) : Regular (fun σ => F σ + G σ) := by
  obtain ⟨C,hC,hF⟩ := h.bound
  obtain ⟨D,hD,hG⟩ := g.bound
  exact ⟨h.meas.add g.meas,C+D,add_nonneg hC hD,fun σ => (norm_add_le _ _).trans (add_le_add (hF σ) (hG σ))⟩

theorem Regular.integrable {ν : Measure ClockLevel} [IsFiniteMeasure ν] (h : Regular F) (σ : Times)
    (u : ClockLevel) : Integrable (fun r => F (Function.update σ u r)) ν := by
  obtain ⟨C,_,hF⟩ := h.bound
  exact (integrable_const C).mono' (h.meas.comp (measurable_update σ)).aestronglyMeasurable
    (.of_forall fun _ => hF _)

theorem Draw.measurableDomain (a : ClockLevel) (b : Option ClockLevel) :
    MeasurableSet {p : Times × ClockLevel | p.2 ∈ domain p.1 a b} := by
  have h (i : ClockLevel) : Measurable (fun z : Times × ClockLevel => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h' : Measurable (fun z : Times × ClockLevel => z.2) := measurable_snd
  cases b with
  | none =>
    have h₀ := measurableSet_le h' (measurable_const (a := (1:ClockLevel)))
    exact (measurableSet_lt (h a) measurable_snd).inter
      h₀
  | some b =>
    have h₀ := measurableSet_lt h' (h b)
    exact (measurableSet_lt (h a) measurable_snd).inter
      h₀

theorem Draw.measurable (d : Draw) (hL : Measurable w.left) (hR : Measurable w.right)
    (hF : Measurable F) : Measurable (fun σ => d.apply w σ F) := by
  cases d with
  | stay => exact hF
  | join p k =>
    exact ((hL.comp (measurable_pi_apply p)).sub
      (measurable_const.mul (hR.comp (measurable_pi_apply p)))).mul hF
  | birth u a b =>
    let S := {p : Times × ClockLevel | p.2 ∈ domain p.1 a b}
    let H (p : Times × ClockLevel) := F (Function.update p.1 u p.2)
    have hH : Measurable H := hF.comp (measurable_update' (a := u))
    have he (σ : Times) : (birth u a b).apply w σ F =
        -(∫ r, S.indicator H (σ,r) ∂w.free) := by
      change -(∫ r in domain σ a b, F (Function.update σ u r) ∂w.free) =
        -(∫ r, (domain σ a b).indicator (fun z => F (Function.update σ u z)) r ∂w.free)
      rw [integral_indicator (by cases b <;> simp [domain,measurableSet_Ioc,measurableSet_Ioo])]
    simp_rw [he]
    exact ((hH.indicator (measurableDomain a b)).stronglyMeasurable.integral_prod_right'.measurable).neg

theorem Draw.regular (d : Draw) (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    (hF : Regular F) : Regular (fun σ => d.apply w σ F) := by
  refine ⟨d.measurable hL hR hF.meas,?_⟩
  obtain ⟨C,hC,h⟩ := hF.bound
  have hA := hw.b_nonneg
  cases d with
  | stay => exact ⟨C,hC,h⟩
  | join p k =>
    refine ⟨(A+k*A)*C,by positivity,fun σ => ?_⟩
    rw [apply,norm_mul]
    refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hw.left _) ?_)) (h _) (norm_nonneg _) (by positivity)
    rw [norm_mul,Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hw.right _) (Nat.cast_nonneg _)
  | birth u a b =>
    refine ⟨C*M,mul_nonneg hC hw.m_nonneg,fun σ => ?_⟩
    rw [apply,norm_neg]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun _ => h _)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [measureReal_restrict_apply_univ]
    exact (measureReal_mono (subset_univ _)).trans hw.free

end
end SKSharp.Heat.Placement
