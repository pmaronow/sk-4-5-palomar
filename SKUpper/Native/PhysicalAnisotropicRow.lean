module
public import SKUpper.Native.RowDictionary
public import SKUpper.Native.StableRestTailPotential

public section
noncomputable section

open Set QuantitativePaper QuantitativeFollowup FourPapersCommon

namespace SKUpper

private def restSpeedBudget (D : Trial) : ℝ :=
  fieldSpeed D.β D.ρ + (((D.N : ℝ) + 1) / (D.N : ℝ)) * (D.β ^ 2 * oldTime D)

private theorem fieldSpeed_pos_of_time (D : Trial) (hρ : 0 < D.ρ) : 0 < fieldSpeed D.β D.ρ :=
  mul_pos (sq_pos_of_pos D.positiveBeta) hρ

private theorem fieldSpeed_le_restSpeedBudget (D : Trial) :
    fieldSpeed D.β D.ρ ≤ restSpeedBudget D := by
  unfold restSpeedBudget oldTime
  have htime := sub_nonneg.mpr D.timeRange.2
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) htime))

private theorem restSpeedBudget_pos (D : Trial) (hρ : 0 < D.ρ) : 0 < restSpeedBudget D :=
  (fieldSpeed_pos_of_time D hρ).trans_le (fieldSpeed_le_restSpeedBudget D)

private def physicalAsRestTrial (D : Trial) (hρ : 0 < D.ρ) : Trial where
  N := D.N + 1
  β := Real.sqrt (restSpeedBudget D)
  ρ := fieldSpeed D.β D.ρ / restSpeedBudget D
  s := D.s
  positiveSize := Nat.zero_lt_succ _
  positiveBeta := Real.sqrt_pos.mpr (restSpeedBudget_pos D hρ)
  timeRange := ⟨div_nonneg (fieldSpeed_pos_of_time D hρ).le (restSpeedBudget_pos D hρ).le,
    (div_le_one (restSpeedBudget_pos D hρ)).mpr (fieldSpeed_le_restSpeedBudget D)⟩
  floorRange := D.floorRange
  profile := D.profile

private theorem restPhysicalTimeRange (D : Trial) (hρ : 0 < D.ρ) :
    (physicalAsRestTrial D hρ).ρ ∈ Ioc (0 : ℝ) 1 :=
  ⟨div_pos (fieldSpeed_pos_of_time D hρ) (restSpeedBudget_pos D hρ),
    (physicalAsRestTrial D hρ).timeRange.2⟩

private theorem physicalAsRest_fieldSpeed (D : Trial) (hρ : 0 < D.ρ) :
    fieldSpeed (physicalAsRestTrial D hρ).β (physicalAsRestTrial D hρ).ρ =
      fieldSpeed D.β D.ρ := by
  change (Real.sqrt (restSpeedBudget D))^2 *
    (fieldSpeed D.β D.ρ / restSpeedBudget D) = fieldSpeed D.β D.ρ
  rw [Real.sq_sqrt (restSpeedBudget_pos D hρ).le, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (restSpeedBudget_pos D hρ).ne']

private theorem physicalAsRest_bondVariance (D : Trial) (hρ : 0 < D.ρ) :
    (physicalAsRestTrial D hρ).β ^ 2 * oldTime (physicalAsRestTrial D hρ) /
      ((physicalAsRestTrial D hρ).N : ℝ) = D.β ^ 2 * oldTime D / (D.N : ℝ) := by
  have hN : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hN' : (0 : ℝ) < (D.N : ℝ) + 1 := by positivity
  change (Real.sqrt (restSpeedBudget D))^2 *
    (1 - fieldSpeed D.β D.ρ / restSpeedBudget D) / ((D.N + 1 : ℕ) : ℝ) = _
  rw [Real.sq_sqrt (restSpeedBudget_pos D hρ).le, mul_sub, mul_one, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (restSpeedBudget_pos D hρ).ne', Nat.cast_add, Nat.cast_one]
  unfold restSpeedBudget
  rw [add_sub_cancel_left]
  field_simp [hN.ne', hN'.ne']

private theorem physicalAsRest_row (D : Trial) (hρ : 0 < D.ρ) :
    stableRestRestartRow (physicalAsRestTrial D hρ) = physicalRow D := by
  have hBond := physicalAsRest_bondVariance D hρ
  have hField := physicalAsRest_fieldSpeed D hρ
  unfold stableRestRestartRow physicalRow
  rw [hBond, hField]
  rfl

def physicalAnisotropicRow (D : Trial) (hρ : 0 < D.ρ) : AnisotropicSpinModel D.N :=
  stableRestRow (physicalAsRestTrial D hρ) (restPhysicalTimeRange D hρ)

theorem physicalAnisotropicRow_variance (D : Trial) (hρ : 0 < D.ρ) (i : Fin D.N) :
    (physicalAnisotropicRow D hρ).variance i = fieldSpeed D.β D.ρ :=
  physicalAsRest_fieldSpeed D hρ

def physicalAnisotropicDisorder {m : ℕ} (g : Couplings m) : AnisotropicDisorder m :=
  WithLp.toLp 2 (fun e => if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0)

private theorem physicalAnisotropicDisorder_strict {m : ℕ} (g : Couplings m) (e : Edge m) :
    physicalAnisotropicDisorder g ⟨e.val, e.property.le⟩ = g e := by
  change (if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0) = g e
  simp only [dite_eq_left e.property]

theorem physicalRowPotential_eq_anisotropic (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (q : Level) (x : Fin D.N → ℝ) :
    rowPotential (physicalRow D) g q x =
      anisotropicMeasureTailPotential (physicalAnisotropicRow D hρ) D.profile.val q
        (anisotropicParameterPoint (physicalAnisotropicDisorder g) (WithLp.toLp 2 x)) := by
  have h := stableRestRowPotential_eq_native (physicalAsRestTrial D hρ) (restPhysicalTimeRange D hρ)
    (physicalAnisotropicDisorder g) q x
  have hg : (fun e : Edge D.N => physicalAnisotropicDisorder g ⟨e.val, e.property.le⟩) = g :=
    funext (physicalAnisotropicDisorder_strict g)
  change rowPotential (stableRestRestartRow (physicalAsRestTrial D hρ))
    (fun e : Edge D.N => physicalAnisotropicDisorder g ⟨e.val, e.property.le⟩) q x = _ at h
  rw [physicalAsRest_row D hρ, hg] at h
  exact h

end SKUpper
