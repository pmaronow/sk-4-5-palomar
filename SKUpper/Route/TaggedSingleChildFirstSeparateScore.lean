module
public import SKUpper.Route.TaggedSingleChildFirstRankReads
public import SKUpper.Route.TaggedSingleChildCurrentProduct
import SKUpper.Assemblies.III.ScalarColumnFlowBasics
import all SKUpper.Route.TaggedSingleChildFirstRankReads
import QuantitativeFollowup.ScalarFutureContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem singleFirstSeparateReadout_measurable {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D) (A : singleForkAppendsChoice D p) :
    Measurable (fun z : (AddressChoice A.val.base.vertices × AddressChoice A.val.base.vertices) × ℝ =>
      singleFirstSeparateReadout A z.1.1 z.1.2 z.2) := by
  let Y := AddressChoice A.val.base.vertices
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  let a := varianceMap D p
  let Z := (Y × Y) × ℝ
  let μ := fun z : Z => scalarColumnGradient D a z.2
  let v := fun z : Z => deriv (scalarColumnGradient D a) z.2
  have hμ : Measurable μ :=
    (((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable).comp
      measurable_snd
  have hv : Measurable v := by
    have hm : Measurable (fun y : ℝ => deriv (scalarColumnGradient D a) y) := by
      simp only [scalarColumnGradient_deriv]
      exact ((Paper.continuous_parisiHessian_all _ _).comp (continuous_const.prodMk continuous_id)).measurable
    exact hm.comp measurable_snd
  obtain ⟨hP,hQ⟩ := singleForkFirstPairReads_joint clock p
  let cut (b : Z → Y) := fun z : Z => if choiceAddress D T (b z) = (t,p) then (1 : ℝ) else 0
  let vRead (b : Z → Y) (i : Fin 2) := fun z : Z =>
    if (choiceAddress D T (b z)).1 = T.terminal i then singleForkFirstPairRead D p (choiceAddress D T (b z)).2 z.2 else 0
  let sRead (b : Z → Y) (i : Fin 2) := fun z : Z =>
    if (choiceAddress D T (b z)).1 = T.terminal i then singleForkFirstPairSlope D p (choiceAddress D T (b z)).2 z.2 else 0
  have measures (b : Z → Y) (h : Measurable b) :
      Measurable (cut b) ∧ (∀ i, Measurable (vRead b i)) ∧ ∀ i, Measurable (sRead b i) := by
    have hb := (measurable_choiceAddress D T).comp h
    have hConst : Measurable (fun _ : Z => (t,p)) := measurable_const
    have hcut := measurableSet_eq_fun hb hConst
    have ho (i : Fin 2) : MeasurableSet {z : Z | (choiceAddress D T (b z)).1 = T.terminal i} :=
      measurableSet_eq_fun hb.fst measurable_const
    let data : Z → Level × ℝ := fun z => ((choiceAddress D T (b z)).2,z.2)
    have hData : Measurable data := hb.snd.prodMk measurable_snd
    have hRead : Measurable (fun z : Z => singleForkFirstPairRead D p (choiceAddress D T (b z)).2 z.2) := by
      change Measurable ((fun w : Level × ℝ => singleForkFirstPairRead D p w.1 w.2) ∘ data)
      exact hP.comp hData
    have hSlope : Measurable (fun z : Z => singleForkFirstPairSlope D p (choiceAddress D T (b z)).2 z.2) := by
      change Measurable ((fun w : Level × ℝ => singleForkFirstPairSlope D p w.1 w.2) ∘ data)
      exact hQ.comp hData
    exact ⟨Measurable.ite hcut measurable_const measurable_const,
      fun i => Measurable.ite (ho i) hRead measurable_const,
      fun i => Measurable.ite (ho i) hSlope measurable_const⟩
  let b : Z → Y := fun z => z.1.1
  let c : Z → Y := fun z => z.1.2
  obtain ⟨hcb,hvb,hsb⟩ := measures b measurable_fst.fst
  obtain ⟨hcc,hvc,hsc⟩ := measures c measurable_fst.snd
  have hsb0 := hsb 0
  have hsb1 := hsb 1
  have hsc0 := hsc 0
  have hsc1 := hsc 1
  have hvb0 := hvb 0
  have hvb1 := hvb 1
  have hvc0 := hvc 0
  have hvc1 := hvc 1
  have raw (z : Z) : singleFirstSeparateReadout A (b z) (c z) z.2 =
      2 * (sRead b 0 z * sRead c 1 z + sRead b 1 z * sRead c 0 z) +
      cut b z * (4 * v z * μ z * (sRead c 0 z + sRead c 1 z) +
        2 * (v z)^2 * (vRead c 0 z + vRead c 1 z)) +
      cut c z * (4 * v z * μ z * (sRead b 0 z + sRead b 1 z) +
        2 * (v z)^2 * (vRead b 0 z + vRead b 1 z)) +
      12 * (v z)^2 * (μ z)^2 * cut b z * cut c z := rfl
  rw [show (fun z : Z => singleFirstSeparateReadout A z.1.1 z.1.2 z.2) =
    (fun z : Z => 2 * (sRead b 0 z * sRead c 1 z + sRead b 1 z * sRead c 0 z) +
      cut b z * (4 * v z * μ z * (sRead c 0 z + sRead c 1 z) +
        2 * (v z)^2 * (vRead c 0 z + vRead c 1 z)) +
      cut c z * (4 * v z * μ z * (sRead b 0 z + sRead b 1 z) +
        2 * (v z)^2 * (vRead b 0 z + vRead b 1 z)) +
      12 * (v z)^2 * (μ z)^2 * cut b z * cut c z) from funext raw]
  have m₂ : Measurable (fun _ : Z => (2 : ℝ)) := measurable_const
  have m₄ : Measurable (fun _ : Z => (4 : ℝ)) := measurable_const
  have m₁₂ : Measurable (fun _ : Z => (12 : ℝ)) := measurable_const
  have first := m₂.mul ((hsb0.mul hsc1).add (hsb1.mul hsc0))
  have vμ := (m₄.mul hv).mul hμ
  have v₂ := m₂.mul (hv.pow_const 2)
  have left := hcb.mul ((vμ.mul (hsc0.add hsc1)).add (v₂.mul (hvc0.add hvc1)))
  have right := hcc.mul ((vμ.mul (hsb0.add hsb1)).add (v₂.mul (hvb0.add hvb1)))
  have last := ((((m₁₂.mul (hv.pow_const 2)).mul (hμ.pow_const 2)).mul hcb).mul hcc)
  exact ((first.add left).add right).add last

private theorem abs_sum_budget {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem abs_product_budget {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem pairRead_bound (D : Trial) (p r : Level) (x : ℝ) :
    |singleForkFirstPairRead D p r x| ≤ 1 := by
  let β := Real.sqrt (scalarSpeed D)
  let a := varianceMap D p
  let b := varianceMap D r
  let μ := imageProfile D
  rw [← Real.norm_eq_abs]
  unfold singleForkFirstPairRead scalarFutureSquareExtended
  exact (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (.of_forall fun w => by
    change ‖Paper.parisiGradient β μ (b,scalarFutureEndpointExtended β μ a b x w)^2‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (Paper.norm_parisiGradient_le_one β μ _))).trans_eq (by simp)

private theorem pairSlope_bound (D : Trial) (p r : Level) (x : ℝ) :
    |singleForkFirstPairSlope D p r x| ≤ 2 * Real.exp ((Real.sqrt (scalarSpeed D))^2) := by
  let β := Real.sqrt (scalarSpeed D)
  let a := varianceMap D p
  let b := varianceMap D r
  rw [← Real.norm_eq_abs]
  unfold singleForkFirstPairSlope scalarFutureSquareDerivativeExtended
  exact (norm_integral_le_of_norm_le (integrable_const (2 * Real.exp (β^2)))
    (.of_forall fun w => scalarFutureSquareDerivativeExtended_integrand_bound β
      (imageProfile D) a b x w)).trans_eq (by simp [β])

theorem singleFirstSeparateReadout_bounded {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    ∃ B : ℝ, ∀ (b c : AddressChoice A.val.base.vertices) (x : ℝ),
      |singleFirstSeparateReadout A b c x| ≤ B := by
  let J := 2 * Real.exp ((Real.sqrt (scalarSpeed D))^2)
  refine ⟨2 * (J * J + J * J) + 1 * (4 * 1 * 1 * (J + J) + 2 * 1 * (1 + 1)) +
    1 * (4 * 1 * 1 * (J + J) + 2 * 1 * (1 + 1)) + 12 * 1 * 1 * 1 * 1,?_⟩
  intro b c x
  let Y := AddressChoice A.val.base.vertices
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  let a := varianceMap D p
  let μ := scalarColumnGradient D a x
  let v := deriv (scalarColumnGradient D a) x
  let cut (r : Y) : ℝ := if choiceAddress D T r = (t,p) then 1 else 0
  let P (i : Fin 2) (r : Y) :=
    if (choiceAddress D T r).1 = T.terminal i then singleForkFirstPairRead D p (choiceAddress D T r).2 x else 0
  let Q (i : Fin 2) (r : Y) :=
    if (choiceAddress D T r).1 = T.terminal i then singleForkFirstPairSlope D p (choiceAddress D T r).2 x else 0
  have hm : |μ| ≤ 1 := by rw [← Real.norm_eq_abs]; exact Paper.norm_parisiGradient_le_one _ _ _
  have hv : |v| ≤ 1 := by
    rw [← Real.norm_eq_abs,show v = Paper.parisiHessian (Real.sqrt (scalarSpeed D))
      (imageProfile D) (a,x) from scalarColumnGradient_deriv D a x]
    exact Paper.norm_parisiHessian_le_one_all _ _ _
  have hm2 : |μ^2| ≤ 1 := by rw [pow_two]; exact (abs_product_budget hm hm).trans_eq (by norm_num)
  have hv2 : |v^2| ≤ 1 := by rw [pow_two]; exact (abs_product_budget hv hv).trans_eq (by norm_num)
  have hcut (r : Y) : |cut r| ≤ 1 := by unfold cut; split_ifs <;> norm_num
  have hP (i : Fin 2) (r : Y) : |P i r| ≤ 1 := by
    unfold P
    split_ifs
    · exact pairRead_bound D p _ x
    · norm_num
  have hQ (i : Fin 2) (r : Y) : |Q i r| ≤ J := by
    unfold Q
    split_ifs
    · exact pairSlope_bound D p _ x
    · rw [abs_zero]
      change 0 ≤ 2 * Real.exp _
      positivity
  have n₂ : |(2 : ℝ)| ≤ 2 := by norm_num
  have n₄ : |(4 : ℝ)| ≤ 4 := by norm_num
  have n₁₂ : |(12 : ℝ)| ≤ 12 := by norm_num
  have ss := abs_product_budget n₂ (abs_sum_budget (abs_product_budget (hQ 0 b) (hQ 1 c))
    (abs_product_budget (hQ 1 b) (hQ 0 c)))
  have mixed (r : Y) := abs_sum_budget
    (abs_product_budget (abs_product_budget (abs_product_budget n₄ hv) hm) (abs_sum_budget (hQ 0 r) (hQ 1 r)))
    (abs_product_budget (abs_product_budget n₂ hv2) (abs_sum_budget (hP 0 r) (hP 1 r)))
  have cuts := abs_product_budget (abs_product_budget (abs_product_budget (abs_product_budget n₁₂ hv2) hm2)
    (hcut b)) (hcut c)
  exact abs_sum_budget (abs_sum_budget (abs_sum_budget ss (abs_product_budget (hcut b) (mixed c)))
    (abs_product_budget (hcut c) (mixed b))) cuts

end SKUpper.Route
