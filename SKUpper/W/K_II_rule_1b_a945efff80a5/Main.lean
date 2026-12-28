module
public import SKUpper.Statements.II.ReceivingRuleProjectionParts

open MeasureTheory Filter
open scoped BigOperators

public theorem SKUpper.W.K_II_rule_1b_a945efff80a5.main :
    SKUpper.ReceivingRuleUnusedPairStatement := by
  intro Ω m P hP Hz n hzm y y' c hy hy' hc hb hfactor hmean hmean'
  have hybound (x : Ω) (j : Fin n) : |y x j| ≤ 1 := (hb x j).1
  have hy'bound (x : Ω) (j : Fin n) : |y' x j| ≤ 1 := (hb x j).2.1
  have hcbound (x : Ω) (j : Fin n) : |c x j| ≤ 1 := (hb x j).2.2

  have hy_m : Measurable[m] y := hy.mono hzm le_rfl
  have hy'_m : Measurable[m] y' := hy'.mono hzm le_rfl

  have hycoord (j : Fin n) : Measurable[m] (fun x => y x j) :=
    (measurable_pi_apply j).comp hy_m
  have hy'coord (j : Fin n) : Measurable[m] (fun x => y' x j) :=
    (measurable_pi_apply j).comp hy'_m
  have hccoord (j : Fin n) : Measurable[Hz] (fun x => c x j) :=
    (measurable_pi_apply j).comp hc

  have hbdd_int (g : Ω → ℝ) (hg : Measurable[m] g) (C : ℝ)
      (hC : ∀ x, |g x| ≤ C) : Integrable g P :=
    Integrable.of_bound (μ := P) hg.aestronglyMeasurable C
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hC x))
  have hprod_int (j : Fin n) :
      Integrable (fun x => y x j * y' x j) P :=
    hbdd_int (fun x => y x j * y' x j) ((hycoord j).mul (hy'coord j)) 1
      (fun x => by
        rw [abs_mul]
        exact le_of_le_of_eq
          (mul_le_mul (hybound x j) (hy'bound x j) (abs_nonneg _) zero_le_one)
          (one_mul 1))
  have hc2_int (j : Fin n) :
      Integrable (fun x => (c x j) ^ 2) P :=
    hbdd_int (fun x => (c x j) ^ 2)
      (((hccoord j).pow_const 2).mono hzm le_rfl) 1
      (fun x => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hcbound x j))
  have hterm_int (j : Fin n) :
      Integrable (fun x => y x j * y' x j - (c x j) ^ 2) P :=
    (hprod_int j).sub (hc2_int j)

  let clip (j : Fin n) : (Fin n → ℝ) → ℝ :=
    fun v => max (-1) (min 1 (v j))
  have hclip_meas (j : Fin n) : Measurable (clip j) := by
    show Measurable (fun v : Fin n → ℝ => max (-1) (min 1 (v j)))
    exact measurable_const.max (measurable_const.min (measurable_pi_apply j))
  have hclip_bound (j : Fin n) (v : Fin n → ℝ) : |clip j v| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclip_eq (j : Fin n) (v : Fin n → ℝ) (hv : |v j| ≤ 1) :
      clip j v = v j := by
    have hv' := abs_le.mp hv
    show max (-1) (min 1 (v j)) = v j
    rw [min_eq_right hv'.2, max_eq_right hv'.1]

  have hclip_prod (j : Fin n) :
      (fun x => clip j (y x) * clip j (y' x)) =ᵐ[P]
        (fun x => y x j * y' x j) :=
    ae_of_all _ (fun x => by
      show clip j (y x) * clip j (y' x) = y x j * y' x j
      rw [hclip_eq j (y x) (hybound x j), hclip_eq j (y' x) (hy'bound x j)])
  have hclip_y (j : Fin n) :
      (clip j ∘ y) =ᵐ[P] (fun x => y x j) :=
    ae_of_all _ (fun x => hclip_eq j (y x) (hybound x j))
  have hclip_y' (j : Fin n) :
      (clip j ∘ y') =ᵐ[P] (fun x => y' x j) :=
    ae_of_all _ (fun x => hclip_eq j (y' x) (hy'bound x j))

  have hce_y (j : Fin n) :
      P[(clip j ∘ y) | Hz] =ᵐ[P] (fun x => c x j) :=
    (condExp_congr_ae (m := Hz) (hclip_y j)).trans (hmean j)
  have hce_y' (j : Fin n) :
      P[(clip j ∘ y') | Hz] =ᵐ[P] (fun x => c x j) :=
    (condExp_congr_ae (m := Hz) (hclip_y' j)).trans (hmean' j)

  have hprod_cond (j : Fin n) :
      P[(fun x => y x j * y' x j) | Hz] =ᵐ[P] (fun x => (c x j) ^ 2) := by
    have h1 := condExp_congr_ae (m := Hz) (hclip_prod j)
    have h2 := hfactor (clip j) (clip j) (hclip_meas j) (hclip_meas j)
      (fun v => ⟨hclip_bound j v, hclip_bound j v⟩)
    filter_upwards [h1.symm, h2, hce_y j, hce_y' j] with x e1 e2 e3 e4
    rw [e1, e2, e3, e4, pow_two]

  have hc2_cond (j : Fin n) :
      P[(fun x => (c x j) ^ 2) | Hz] = (fun x => (c x j) ^ 2) :=
    condExp_of_stronglyMeasurable hzm
      ((hccoord j).pow_const 2).stronglyMeasurable (hc2_int j)

  have hterm_cond (j : Fin n) :
      P[(fun x => y x j * y' x j - (c x j) ^ 2) | Hz] =ᵐ[P] 0 := by
    have h1 : P[(fun x => y x j * y' x j - (c x j) ^ 2) | Hz] =ᵐ[P]
        P[(fun x => y x j * y' x j) | Hz] - P[(fun x => (c x j) ^ 2) | Hz] :=
      condExp_sub (hprod_int j) (hc2_int j) Hz
    rw [hc2_cond j] at h1
    refine h1.trans ?_
    filter_upwards [hprod_cond j] with x e
    simp [e]

  have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun j x => y x j * y' x j - (c x j) ^ 2)
    (fun j _ => hterm_int j) Hz
  have hfun : (fun x => ∑ j, (y x j * y' x j - (c x j) ^ 2)) =
      ∑ j ∈ Finset.univ, (fun x => y x j * y' x j - (c x j) ^ 2) := by
    funext x
    simp [Finset.sum_apply]
  rw [hfun]
  refine hsum.trans ?_
  have hall : ∀ᵐ x ∂P, ∀ j : Fin n,
      P[(fun x => y x j * y' x j - (c x j) ^ 2) | Hz] x = 0 :=
    ae_all_iff.2 hterm_cond
  filter_upwards [hall] with x hx
  rw [Finset.sum_apply]
  simp only [Pi.zero_apply]
  exact Finset.sum_eq_zero (fun j _ => hx j)
