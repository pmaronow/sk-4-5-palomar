module
public import SKUpper.Statements.II.ReceivingRuleProjectionParts

@[expose] public section
noncomputable section

open MeasureTheory Filter

public theorem SKUpper.W.K_II_rule_1a_5867905645ea.main :
    SKUpper.ReceivingRuleCancellationStatement := by
  intro Ω m P hP Hd Hz hDH hZm r hr
  letI : SigmaFinite (P.trim (hDH.trans hZm)) := inferInstance
  letI : SigmaFinite (P.trim hZm) := inferInstance
  constructor
  · intro htest
    let g : Ω → ℝ := P[r | Hz]
    have hgm : StronglyMeasurable[Hz] g := by
      simpa [g] using (stronglyMeasurable_condExp (m := Hz) (μ := P) (f := r))
    let W : Ω → ℝ := fun x => if 0 ≤ g x then 1 else -1
    have hWm : Measurable[Hz] W := by
      apply Measurable.ite
      · exact measurableSet_le measurable_const hgm.measurable
      · exact measurable_const
      · exact measurable_const
    have hWbound : ∃ C : ℝ, ∀ᵐ x ∂P, |W x| ≤ C := by
      refine ⟨1, Filter.Eventually.of_forall ?_⟩
      intro x
      dsimp [W]
      split_ifs <;> norm_num
    have hWr : Integrable (fun x => W x * r x) P :=
      hr.bdd_mul (c := 1) (hWm.mono hZm le_rfl).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          dsimp [W]
          split_ifs <;> norm_num)
    have hpull : P[(fun x => W x * r x) | Hz] =ᵐ[P]
        fun x => W x * P[r | Hz] x :=
      condExp_mul_of_aestronglyMeasurable_left hWm.aestronglyMeasurable hWr hr
    have htestW := htest W hWm hWbound
    have hIntHd :
        ∫ x, P[(fun x => W x * r x) | Hd] x ∂P =
          ∫ x, W x * r x ∂P :=
      integral_condExp (μ := P) (m := Hd) (m₀ := m)
        (f := fun x => W x * r x) (hDH.trans hZm)
    have hRawZero : ∫ x, W x * r x ∂P = 0 := by
      calc
        ∫ x, W x * r x ∂P =
            ∫ x, P[(fun x => W x * r x) | Hd] x ∂P := hIntHd.symm
        _ = ∫ x, (0 : ℝ) ∂P := integral_congr_ae htestW
        _ = 0 := by simp
    have hIntHz :
        ∫ x, P[(fun x => W x * r x) | Hz] x ∂P =
          ∫ x, W x * r x ∂P :=
      integral_condExp (μ := P) (m := Hz) (m₀ := m)
        (f := fun x => W x * r x) hZm
    have hMulInt :
        ∫ x, W x * r x ∂P = ∫ x, W x * g x ∂P := by
      calc
        ∫ x, W x * r x ∂P =
            ∫ x, P[(fun x => W x * r x) | Hz] x ∂P := hIntHz.symm
        _ = ∫ x, W x * g x ∂P := integral_congr_ae hpull
    have hWg : ∀ x, W x * g x = |g x| := by
      intro x
      by_cases hx : 0 ≤ g x
      · simp [W, hx, abs_of_nonneg hx]
      · have hn : g x < 0 := lt_of_not_ge hx
        simp [W, hx, abs_of_neg hn]
    have hAbsZero : ∫ x, |g x| ∂P = 0 := by
      calc
        ∫ x, |g x| ∂P = ∫ x, W x * g x ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => (hWg x).symm)
        _ = ∫ x, W x * r x ∂P := hMulInt.symm
        _ = 0 := hRawZero
    have hgInt : Integrable g P := by
      simpa [g] using (integrable_condExp (μ := P) (m := Hz) (f := r))
    have hAbsAe : (fun x => |g x|) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => abs_nonneg (g x)) hgInt.abs).mp hAbsZero
    change P[r | Hz] =ᵐ[P] 0
    change g =ᵐ[P] 0
    filter_upwards [hAbsAe] with x hx
    exact abs_eq_zero.mp hx
  · intro hgzero W hWm hWbound
    obtain ⟨C, hC⟩ := hWbound
    have hWnorm : ∀ᵐ x ∂P, ‖W x‖ ≤ max C 0 := by
      filter_upwards [hC] with x hx
      calc
        ‖W x‖ = |W x| := Real.norm_eq_abs _
        _ ≤ C := hx
        _ ≤ max C 0 := le_max_left C 0
    have hWr : Integrable (fun x => W x * r x) P :=
      hr.bdd_mul (c := max C 0) (hWm.mono hZm le_rfl).aestronglyMeasurable hWnorm
    have hpull : P[(fun x => W x * r x) | Hz] =ᵐ[P]
        fun x => W x * P[r | Hz] x :=
      condExp_mul_of_aestronglyMeasurable_left hWm.aestronglyMeasurable hWr hr
    have hInnerZero : P[(fun x => W x * r x) | Hz] =ᵐ[P] 0 := by
      calc
        P[(fun x => W x * r x) | Hz] =ᵐ[P]
            fun x => W x * P[r | Hz] x := hpull
        _ =ᵐ[P] 0 := by
          filter_upwards [hgzero] with x hx
          simp [hx]
    have hTower : P[P[(fun x => W x * r x) | Hz] | Hd] =ᵐ[P]
        P[(fun x => W x * r x) | Hd] :=
      condExp_condExp_of_le (μ := P) (m₁ := Hd) (m₂ := Hz) (m₀ := m)
        (f := fun x => W x * r x) hDH hZm
    calc
      P[(fun x => W x * r x) | Hd] =ᵐ[P]
          P[P[(fun x => W x * r x) | Hz] | Hd] := hTower.symm
      _ =ᵐ[P] P[(0 : Ω → ℝ) | Hd] := condExp_congr_ae hInnerZero
      _ =ᵐ[P] 0 := by simp
