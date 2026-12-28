module
public import SX.Mid.Statements.Cone
public import UClippedPhysical
public import ULongCone
public import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main

namespace SKSharp.Mid.Proofs

open MeasureTheory SKUpper SKSharp.UpperFlank

private theorem measurable_squarePart {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {u v : α × β → ℝ} (hu : Measurable u) (hv : Measurable v) (b : ℝ) :
    Measurable (fun p : α × β => (max (|u p| - 2*|v p| - b) 0)^2) :=
  ((((hu.abs).sub ((hv.abs).const_mul 2)).sub_const b).max measurable_const).pow_const 2

private theorem measurable_fixFirst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α × β → ℝ} (hF : Measurable F) (a : α) : Measurable (fun x : β => F (a, x)) := by
  have hs : Measurable (fun x : β => (a, x)) := measurable_const.prodMk measurable_id
  exact hF.comp hs

private theorem measurable_centeredPair (D : Trial) {γ : Type*} [MeasurableSpace γ]
    {f : γ → Level} {g : γ → Sample D} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => centeredSelf D (f p) (g p)) := by
  have hpair : Measurable (fun p => (f p, g p)) := hf.prodMk hg
  have hj : Measurable (fun z : Level × Sample D => centeredSelf D z.1 z.2) :=
    actualCenteredSelf_joint D
  have h := hj.comp hpair
  exact h

private theorem coneIntegrand_measurable (D : Trial) (b : ℝ) :
    Measurable (fun p : (Level × Level) × Sample D =>
      (max (|centeredSelf D p.1.1 p.2| - 2*|centeredSelf D p.1.2 p.2| - b) 0)^2) := by
  have hf1 : Measurable (fun p : (Level × Level) × Sample D => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hf2 : Measurable (fun p : (Level × Level) × Sample D => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hg : Measurable (fun p : (Level × Level) × Sample D => p.2) := measurable_snd
  have hU := measurable_centeredPair D hf1 hg
  have hV := measurable_centeredPair D hf2 hg
  exact measurable_squarePart hU hV b

private theorem coneIntegrand_le_one (D : Trial) {b : ℝ} (hb : 0 ≤ b) (a c : Level) (x : Sample D) :
    (max (|centeredSelf D a x| - 2*|centeredSelf D c x| - b) 0)^2 ≤ 1 := by
  have hu := actualCenteredSelf_abs_le D a x
  have hv := abs_nonneg (centeredSelf D c x)
  have hm : max (|centeredSelf D a x| - 2*|centeredSelf D c x| - b) 0 ≤ 1 :=
    max_le (by linarith only [hu, hv, hb]) zero_le_one
  exact pow_le_one₀ (le_max_right _ _) hm

private theorem coneInner_integrable (D : Trial) {b : ℝ} (hb : 0 ≤ b) (z : Level × Level) :
    Integrable (fun x => (max (|centeredSelf D z.1 x| - 2*|centeredSelf D z.2 x| - b) 0)^2)
      (physicalLaw D) := by
  have hP := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hm := measurable_fixFirst (coneIntegrand_measurable D b) z
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  show ‖(max (|centeredSelf D z.1 x| - 2*|centeredSelf D z.2 x| - b) 0)^2‖ ≤ 1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact coneIntegrand_le_one D hb z.1 z.2 x

private theorem actualConeAt_measurable' (D : Trial) (b : ℝ) :
    Measurable (actualConeAt D b) := by
  have hP := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have h : StronglyMeasurable (fun z : Level × Level =>
      ∫ x, (max (|centeredSelf D z.1 x| - 2*|centeredSelf D z.2 x| - b) 0)^2 ∂physicalLaw D) :=
    (coneIntegrand_measurable D b).stronglyMeasurable.integral_prod_right
  exact h.measurable

private theorem actualConeAt_le_one (D : Trial) {b : ℝ} (hb : 0 ≤ b) (z : Level × Level) :
    actualConeAt D b z ≤ 1 := by
  have hP := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  calc actualConeAt D b z
      = ∫ x, (max (|centeredSelf D z.1 x| - 2*|centeredSelf D z.2 x| - b) 0)^2 ∂physicalLaw D := rfl
    _ ≤ ∫ _x, (1:ℝ) ∂physicalLaw D :=
        integral_mono (coneInner_integrable D hb z) (integrable_const 1)
          (fun x => coneIntegrand_le_one D hb z.1 z.2 x)
    _ = 1 := by simp

private theorem actualConeAt_integrable (D : Trial) {b : ℝ} (hb : 0 ≤ b)
    (π : Measure (Level × Level)) [IsFiniteMeasure π] :
    Integrable (actualConeAt D b) π := by
  refine Integrable.of_bound (actualConeAt_measurable' D b).aestronglyMeasurable 1
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (actualConeAt_nonneg D b z)]
  exact actualConeAt_le_one D hb z

public theorem ConeIntegrals : SKSharp.MidConeIntegralsStatement := by
  unfold SKSharp.MidConeIntegralsStatement
  intro D b hb π hπ
  exact ⟨fun z => coneInner_integrable D hb z, actualConeAt_measurable' D b,
    actualConeAt_integrable D hb π⟩

end SKSharp.Mid.Proofs
