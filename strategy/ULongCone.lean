module
public import ULongClipTail
public import UOrderedBandReceipt
public import ULongExtraScale

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def actualConeAt (D : Trial) (b : ℝ) (z : Level × Level) : ℝ :=
  ∫ x, (max (|centeredSelf D z.1 x|-2*|centeredSelf D z.2 x|-b) 0)^2 ∂physicalLaw D

def actualCone (D : Trial) (b : ℝ) (π : Measure (Level × Level)) : ℝ :=
  ∫ z, actualConeAt D b z ∂π

theorem actualConeAt_nonneg (D : Trial) (b : ℝ) (z : Level×Level) :
    0 ≤ actualConeAt D b z := integral_nonneg fun _ => sq_nonneg _

open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP mcq)

theorem actualConeAt_le_clipTailAt (D : Trial) {b : ℝ} (hb : 0 ≤ b) (z : Level×Level) :
    actualConeAt D b z ≤ clipTailAt D (2*b) z.1 := by
  have h := mcq D z.1
  let u := centeredSelf D z.1
  let v := centeredSelf D z.2
  let f := fun x => (max (|u x|-2*|v x|-b) 0)^2
  let g := fun x => if b < |u x| then u x^2 else 0
  have hg : Integrable g (physicalLaw D) :=
    intP D ((h.pow_const 2).ite (measurableSet_lt measurable_const h.abs) measurable_const) 1 (fun x => by
      unfold g
      split_ifs
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D z.1 x)
      · simp)
  have hp (x : Sample D) : f x ≤ g x := by
    unfold f g
    split_ifs with hx
    · rw [← sq_abs (u x)]
      apply pow_le_pow_left₀ (le_max_right _ _) _ 2
      exact max_le (by linarith only [hb,abs_nonneg (v x)]) (abs_nonneg _)
    · have hle : |u x|-2*|v x|-b ≤ 0 := by linarith only [le_of_not_gt hx,abs_nonneg (v x)]
      rw [max_eq_right hle,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
  change (∫ x, f x ∂physicalLaw D) ≤ _
  have he : clipTailAt D (2*b) z.1 = ∫ x,g x ∂physicalLaw D := by
    unfold clipTailAt g u
    rw [show (2*b)/2=b by ring]
  rw [he]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hg (.of_forall hp)

theorem actualCone_le_marginal_tail (D : Trial) {b : ℝ} (hb : 0 ≤ b)
    {π : Measure (Level × Level)} {η : Measure Level} [IsFiniteMeasure η]
    (hπ : π.map Prod.fst ≤ (2:ℝ≥0∞) • η) :
    actualCone D b π ≤ 2*(∫ q, clipTailAt D (2*b) q ∂η) := by
  let g := clipTailAt D (2*b)
  let : IsFiniteMeasure ((2:ℝ≥0∞) • η) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have hInt : Integrable g ((2:ℝ≥0∞) • η) := clipTailAt_integrable D (2*b) _
  have hMap := hInt.mono_measure hπ
  have hg := clipTailAt_measurable D (2*b)
  have hC : Integrable (g ∘ Prod.fst) π :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable).1 hMap
  have h := integral_mono_of_nonneg (.of_forall (actualConeAt_nonneg D b)) hC
    (.of_forall (actualConeAt_le_clipTailAt D hb))
  have hEq := integral_map (μ:=π) measurable_fst.aemeasurable hg.aestronglyMeasurable
  have hm := integral_mono_measure hπ (.of_forall (clipTailAt_nonneg D (2*b))) hInt
  change actualCone D b π ≤ _
  calc
    _ ≤ _ := h
    _ = _ := hEq.symm
    _ ≤ _ := hm
    _ = _ := by rw [integral_smul_measure]; norm_num

theorem actualCone_uniform_shell_price (D : Trial) (hD : MomentTrial D)
    {η : Measure Level} (i : ℕ) (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    {π : Measure (Level×Level)} (hπ : π.map Prod.fst ≤ (2:ℝ≥0∞) • η)
    {b Q : ℝ} (hb : radius D.N ≤ b) (hQ : 0 ≤ Q) (hρ₁ : D.ρ ≤ 1)
    (hv₁ : bandValue D.s i ≤ 1)
    (hRange : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ Q*bandValue D.s i) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ
    let cβ := 512*(1+Real.log (1+D.β^2))*(5+4*Q)
    actualCone D b π ≤ cβ*(logSize D.N)^2*(1/(M*v)+1/(M*b)) := by
  intro v M cβ
  let L := logSize D.N
  let c := 512*(1+Real.log (1+D.β^2))
  have hLog : 0 ≤ Real.log (1+D.β^2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have hc : 0 ≤ c := by unfold c; positivity
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans Measure.restrict_le_self)
  have hb₀ := (radius_pos D.positiveSize).trans_le hb
  have hb' : radius D.N ≤ 2*b := hb.trans (by linarith only [hb₀])
  have hm := clipDepth_count D.positiveSize hb'
  have hL := upperLogSize_ge_one D.N
  have hMp : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1)
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hTail := long_clip_tail_price D hD η i hη (mul_pos (by norm_num : (0:ℝ) < 2) hb₀) hQ hρ₁ hv₁ hRange
  refine (actualCone_le_marginal_tail D hb₀.le hπ).trans ((mul_le_mul_of_nonneg_left hTail (by norm_num)).trans ?_)
  let n := ⌈Real.logb 2 (2/(2*b))⌉₊
  have hm' : (n:ℝ) ≤ 5*L := hm
  calc
    _ = c*L*((n:ℝ)*(1/(M*v))+4*Q*(1/(M*b))) := by unfold c; ring
    _ ≤ c*L*((5*L)*(1/(M*v))+4*Q*L*(1/(M*b))) := by
      have h : 4*Q ≤ (4*Q)*L := le_mul_of_one_le_right (by positivity) hL
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hm' (by positivity)) (mul_le_mul_of_nonneg_right h (by positivity)))
        (mul_nonneg hc (zero_le_one.trans hL))
    _ ≤ _ := by
      have ht : c*L*((5*L)*(1/(M*v))+4*Q*L*(1/(M*b))) = c*L^2*(5/(M*v)+4*Q/(M*b)) := by ring
      have hCoeff : cβ = c*(5+4*Q) := rfl
      change _ ≤ cβ*L^2*(1/(M*v)+1/(M*b))
      rw [ht,hCoeff]
      have hV : 0 ≤ 1/(M*v) := by positivity
      have hB : 0 ≤ 1/(M*b) := by positivity
      have h := mul_le_mul_of_nonneg_left (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hQ) hV)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hB)) (mul_nonneg hc (sq_nonneg L))
      linear_combination (norm := ring_nf) h; norm_num

end
end SKSharp.UpperFlank
