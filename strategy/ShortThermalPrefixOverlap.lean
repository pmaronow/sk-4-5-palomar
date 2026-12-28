module
public import ShortThermalPrefixGeometry
public import ShortThermalEarlyRead
public import EnergyRootColumns
public import EnergyPhysicalWeak

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace ENNReal Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem fieldOverlap_measurable (D : Trial) (a b : Option Level) :
    Measurable (fieldOverlap D a b) := by
  have h (c : Option Level) (i : Fin D.N) : Measurable (physicalThermalComponent D c i) := by
    cases c
    · exact spinComponent_measurable D i
    · exact meanComponent_measurable D _ i
  exact (Finset.measurable_sum _ (fun i _ => (h a i).mul (h b i))).const_mul _

theorem fieldOverlap_comm (D : Trial) (a b : Option Level) (z : Sample D) :
    fieldOverlap D a b z = fieldOverlap D b a z := by
  unfold fieldOverlap
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem fieldOverlap_direction (D : Trial) (p u : Level) (z : Path.Point D) :
    fieldOverlap D none (some p) z-fieldOverlap D (some p) (some u) z = direction D p u z := by
  rw [direction_eq_component D]
  simp only [fieldOverlap,physicalThermalComponent,mul_sub,Finset.sum_sub_distrib,div_eq_inv_mul]
  have he : (∑ i, spinComponent D i z * meanComponent D p i z) =
      ∑ i, meanComponent D p i z * spinComponent D i z :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,mul_one]

theorem fieldOverlap_mean_inner (D : Trial) (p u : Level) (z : Path.Point D) :
    fieldOverlap D (some p) (some u) z = ⟪Path.x D p z,Path.x D u z⟫_ℝ := by
  let c := (Real.sqrt (D.N:ℝ))⁻¹
  have hc : c^2 = (D.N : ℝ)⁻¹ := by
    rw [show c = (Real.sqrt (D.N:ℝ))⁻¹ from rfl,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  change (1/(D.N:ℝ)) * (∑ i, meanComponent D p i z*meanComponent D u i z) =
    ⟪c • spinMean D p z.1,c • spinMean D u z.1⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,hc,one_div]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,meanComponent,mul_comm]

theorem fieldOverlap_self (D : Trial) (p : Level) (z : Path.Point D) :
    fieldOverlap D (some p) (some p) z = selfOverlap D p z := by
  rw [fieldOverlap_mean_inner D,Path.selfOverlap_eq_normSq D,real_inner_self_eq_norm_sq]

theorem fieldOverlap_centered (D : Trial) (q : Level) (z : Path.Point D) :
    fieldOverlap D none (some q) z-expectedSelfOverlap D q = planted D q z-longitudinalResidual D q z := by
  have he := fieldOverlap_direction D q q z
  rw [fieldOverlap_self] at he
  rw [planted_eq_residual D q]
  unfold centeredSelf
  linarith only [he]

theorem fieldOverlap_projected (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p u : Level} (hpu : p ≤ u) :
    (fun z : Path.Point D => fieldOverlap D (some p) (some u) z-fieldOverlap D (some p) (some p) z) =ᵐ[Path.law D]
      (Path.law D)[longitudinalResidual D p | Path.past D u] := by
  filter_upwards [directionProjection hN ht hpu] with z hz
  have h₁ := fieldOverlap_direction D p p z
  have h₂ := fieldOverlap_direction D p u z
  change longitudinalResidual D p z-(Path.law D)[longitudinalResidual D p|Path.past D u] z =
    direction D p u z at hz
  change _ = longitudinalResidual D p z at h₁
  linarith only [h₁,h₂,hz]

theorem prefixOldNew_projected (D : Trial) (p q : Level) {H : Sample D → ℝ} (hH : Measurable H) :
    prefixOldNew D p q H =
      ∫ z : Path.Point D, H z*longitudinalResidual D p z*(planted D q z-longitudinalResidual D q z) ∂Path.law D := by
  unfold prefixOldNew
  rw [← Energy.integral_measure_completion (physicalLaw D) (fun z : Sample D =>
    H z*((fieldOverlap D none (some q) z-expectedSelfOverlap D q)*
      (fieldOverlap D none (some p) z-fieldOverlap D (some p) (some p) z)))
    (hH.mul (((fieldOverlap_measurable D none (some q)).sub_const _).mul
      ((fieldOverlap_measurable D none (some p)).sub (fieldOverlap_measurable D (some p) (some p)))))]
  exact integral_congr_ae (.of_forall fun z => by
    dsimp only
    rw [fieldOverlap_centered D q z,fieldOverlap_direction D p p z]
    ring)

theorem prefixParallel_projected (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {q u : Level} (hqu : q ≤ u) {H : Sample D → ℝ} (hH : Measurable H) :
    prefixParallel D p q u H =
      ∫ z : Path.Point D, H z*longitudinalResidual D p z*
        (centeredSelf D q z+(Path.law D)[longitudinalResidual D q|Path.past D u] z) ∂Path.law D := by
  unfold prefixParallel
  rw [← Energy.integral_measure_completion (physicalLaw D) (fun z : Sample D =>
    H z*((fieldOverlap D (some q) (some u) z-expectedSelfOverlap D q)*
      (fieldOverlap D none (some p) z-fieldOverlap D (some p) (some p) z)))
    (hH.mul (((fieldOverlap_measurable D (some q) (some u)).sub_const _).mul
      ((fieldOverlap_measurable D none (some p)).sub (fieldOverlap_measurable D (some p) (some p)))))]
  apply integral_congr_ae
  filter_upwards [fieldOverlap_projected D hN ht hqu] with z hz
  have he : fieldOverlap D (some q) (some u) z-expectedSelfOverlap D q =
      centeredSelf D q z+(Path.law D)[longitudinalResidual D q|Path.past D u] z := by
    change fieldOverlap D (some q) (some u) z-fieldOverlap D (some q) (some q) z = _ at hz
    rw [fieldOverlap_self] at hz
    unfold centeredSelf
    linarith only [hz]
  rw [he,fieldOverlap_direction D p p z]
  ring

theorem prefixTwig_projected (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q) {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {C : ℝ} (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixTwig D p t q H =
      ∫ z : Path.Point D, H z*(Path.law D)[longitudinalResidual D p|Path.past D t] z*planted D q z ∂Path.law D := by
  have hm : Measurable H := hH.mono (vectorSpinPast_le _ _) le_rfl
  unfold prefixTwig
  rw [← Energy.integral_measure_completion (physicalLaw D) (fun z : Sample D =>
    H z*((fieldOverlap D none (some q) z-expectedSelfOverlap D q)*
      (fieldOverlap D (some t) (some p) z-fieldOverlap D (some p) (some p) z)))
    (hm.mul (((fieldOverlap_measurable D none (some q)).sub_const _).mul
      ((fieldOverlap_measurable D (some t) (some p)).sub (fieldOverlap_measurable D (some p) (some p)))))]
  let Z := (Path.law D)[longitudinalResidual D p|Path.past D t]
  let G (z : Path.Point D) := H z * Z z
  have hEq : (∫ z : Path.Point D, H z*((fieldOverlap D none (some q) z-expectedSelfOverlap D q)*
      (fieldOverlap D (some t) (some p) z-fieldOverlap D (some p) (some p) z)) ∂Path.law D) =
        ∫ z : Path.Point D, G z*(planted D q z-longitudinalResidual D q z) ∂Path.law D := by
    apply integral_congr_ae
    filter_upwards [fieldOverlap_projected D hN ht hpt] with z hz
    change fieldOverlap D (some p) (some t) z-fieldOverlap D (some p) (some p) z = Z z at hz
    rw [fieldOverlap_centered D q z,fieldOverlap_comm D (some t) (some p) z,hz]
    unfold G
    ring
  rw [hEq]
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hHp : Measurable[Path.past D p] (fun z : Path.Point D => H z) :=
    hH.mono (Energy.rawPast_le D hN ht p) le_rfl
  have hHt := hHp.mono (Path.pastMono D hpt) le_rfl
  have hHm : MemLp (fun z : Path.Point D => H z) ⊤ (Path.law D) :=
    MemLp.of_bound (hHp.mono (Path.pastLe hN ht p) le_rfl).aestronglyMeasurable C hHb
  have hZm : MemLp Z ⊤ (Path.law D) := (directionMemLp hN ht p p ⊤).condExp le_top
  have hGm : MemLp G ⊤ (Path.law D) := hHm.fun_mul hZm
  have hYi : MemLp (planted D q) ⊤ (Path.law D) :=
    MemLp.of_bound ((planted_joint_measurable D hN ht).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      4 (.of_forall fun z => (Real.norm_eq_abs _).trans_le (planted_abs_le D q z))
  have hXi := directionMemLp hN ht q q ⊤
  have hGq : StronglyMeasurable[Path.past D q] G :=
    (hHt.stronglyMeasurable.mul stronglyMeasurable_condExp).mono (Path.pastMono D htq)
  have hz := longitudinal_pair_adapted_zero hN ht hGq (hGm.mono_exponent le_top)
  simp only [mul_sub]
  rw [integral_sub ((hGm.fun_mul hYi).integrable le_top) ((hGm.fun_mul hXi).integrable le_top),hz,sub_zero]

end
end SKSharp.Thermal
