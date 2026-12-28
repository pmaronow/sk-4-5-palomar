module
public import KProductTransport
public import KDerivativeTransport
public import ShortThermalStieltjes

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open MvPolynomial
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

theorem conditionalMoment_magnetization (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) (hac : a ≤ c) (x : ℝ) :
    conditionalMoment β μ (X 0) a c x = scalarMagnetization β μ a x := by
  rw [conditionalMoment_eq_transition β μ (X 0) a c hac,←compactTransition_of_le β μ hac,
    ←compactTransition_magnetization β hβ μ a c hac x]
  congr 1
  ext y
  simp [polynomialJetField,scalarMagnetization,parisiSpatialJet_one]

theorem conditionalDerivative_magnetization (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) (hac : a ≤ c) (x : ℝ) :
    conditionalDerivative β μ (X 0) a c x = parisiHessian β μ (a,x) := by
  have h := hasDerivAt_conditionalMoment β hβ μ (X 0) a c hac x
  rw [funext (conditionalMoment_magnetization β hβ μ a c hac)] at h
  exact h.unique (hasDerivAt_parisiGradient_spatial_all β μ a x)

theorem conditionalDerivative_gradientSquare_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (x : ℝ) :
    conditionalDerivative β μ gradientSquare a a x =
      2*scalarMagnetization β μ a x*parisiHessian β μ (a,x) := by
  rw [conditionalDerivative_self β hβ μ]
  simp [gradientSquare,polynomialSpatialDerivative_square,polynomialJetField,
    scalarMagnetization,parisiSpatialJet_one,parisiSpatialJet_two]

theorem conditionalMoment_gradientSquare_self (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (x : ℝ) :
    conditionalMoment β μ gradientSquare a a x = scalarMagnetization β μ a x ^ 2 := by
  rw [conditionalMoment_self β hβ μ]
  simp [gradientSquare,polynomialJetField,scalarMagnetization,parisiSpatialJet_one]

def pairMarkMoment (β : ℝ) (μ : Paper.ParisiMeasure) (a c b : Paper.Overlap) (x : ℝ) : ℝ :=
  compactTransition β μ a b (fun y => scalarMagnetization β μ b y*conditionalMoment β μ gradientSquare b c y) x

theorem pairMarkMoment_eval (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c b : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    conditionalProductMean β μ (X 0) gradientSquare a c c x b = pairMarkMoment β μ a c b x := by
  rw [conditionalProductMean_eval β μ (X 0) gradientSquare a c c b hab hbc hbc]
  simp only [conditionalMoment_magnetization β hβ μ b c hbc,pairMarkMoment]

set_option maxHeartbeats 700000 in

theorem scalarPairNode_balance (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) (hac : a ≤ c) (x : ℝ)
    (hCDF : ∀ t ∈ Ioo (a:ℝ) (c:ℝ), ContinuousAt (parisiCDF μ) t) :
    conditionalDerivative β μ gradientSquare a c x +
      parisiCDF μ a*scalarMagnetization β μ a x*conditionalMoment β μ gradientSquare a c x =
      compactTransition β μ a c (fun y => 2*scalarMagnetization β μ c y*parisiHessian β μ (c,y)) x+
      parisiCDF μ c*compactTransition β μ a c (fun y => scalarMagnetization β μ c y^3) x-
        ∫ b in Ioc a c, pairMarkMoment β μ a c b x ∂(μ:Measure Paper.Overlap) := by
  let P := gradientSquare
  let F (t : ℝ) := conditionalProductMean β μ (X 0) P a c c x t
  let G (t : ℝ) := conditionalDerivativeMean β μ P a c x t
  let b (t : ℝ) := max a (kernelLevel t)
  let H (t y : ℝ) := β^2*parisiHessian β μ (b t,y)*conditionalDerivative β μ P (b t) (max (b t) c) y
  let k (t : ℝ) := compactTransition β μ a (b t) (H t) x
  have hb : Continuous b := continuous_const.max continuous_projIcc
  have hH : Continuous (Function.uncurry H) := by
    have h₀ : Continuous (fun z : ℝ×ℝ => ((b z.1:ℝ),z.2)) :=
      (continuous_subtype_val.comp (hb.comp continuous_fst)).prodMk continuous_snd
    have h₁ : Continuous (fun z : ℝ×ℝ => (b z.1,max (b z.1) c,z.2)) :=
      (hb.comp continuous_fst).prodMk (((hb.max continuous_const).comp continuous_fst).prodMk continuous_snd)
    have he : Function.uncurry H = (fun z : ℝ×ℝ => β^2*parisiHessian β μ (b z.1,z.2)) *
        (fun z : ℝ×ℝ => conditionalDerivative β μ P (b z.1) (max (b z.1) c) z.2) := rfl
    have hL : Continuous (fun z : ℝ×ℝ => parisiHessian β μ (b z.1,z.2)) := by
      simpa only [Function.comp_def] using (continuous_parisiHessian_all β μ).comp h₀
    have hR : Continuous (fun z : ℝ×ℝ => conditionalDerivative β μ P (b z.1) (max (b z.1) c) z.2) := by
      simpa only [Function.comp_def] using (continuous_conditionalDerivative β hβ μ P).comp h₁
    rw [he]
    exact (hL.const_mul (β^2)).mul hR
  let K := β^2*kernelBound β P
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (kernelBound_nonneg β _)
  have hHb (t y : ℝ) : ‖H t y‖ ≤ K := by
    unfold H K
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    apply mul_le_mul
    · exact (mul_le_mul_of_nonneg_left (norm_parisiHessian_le_one_all β μ _) (sq_nonneg β)).trans_eq (mul_one _)
    · exact conditionalDerivative_bound β μ P (b t) (max (b t) c) y
    · exact norm_nonneg _
    · exact sq_nonneg _
  have hk : Continuous k := continuous_compactTransition_family β (fun _ => μ) continuous_const
    (fun _ => a) b continuous_const hb (fun _ => x) continuous_const H hH hHb
  have hkb (t : ℝ) : ‖k t‖ ≤ K := compactTransition_bound β μ a (b t) (hHb t) x
  have hb' (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
      b t = kernelLevel t ∧ b t ≤ c ∧ (b t:ℝ) = t := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1.le,ht.2.le.trans c.property.2⟩
    have hπ : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
    have ha : a ≤ kernelLevel t := by rw [hπ]; exact ht.1.le
    have hc : kernelLevel t ≤ c := by rw [hπ]; exact ht.2.le
    have he : (kernelLevel t:ℝ) = t := by rw [hπ]
    have hh : b t = kernelLevel t := max_eq_right ha
    refine ⟨hh,?_,?_⟩
    · rw [hh]; exact hc
    · rw [hh,he]
  have hkEval (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
      k t = compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*parisiHessian β μ (t,y)*conditionalDerivative β μ P (kernelLevel t) c y) x := by
    obtain ⟨he,hbc,hbt⟩ := hb' t ht
    have hkc : kernelLevel t ≤ c := by rw [←he]; exact hbc
    have hr : (kernelLevel t:ℝ) = t := by rw [←he,hbt]
    simp only [k,H,he,max_eq_right hkc,hr]
  have hF (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) : HasDerivAt F (k t) t := by
    have hh := hasDerivAt_conditionalProductMean β hβ μ (X 0) P a c c x
      (show t ∈ Ioo (a:ℝ) (min (c:ℝ) c) by simpa only [min_self] using ht) (hCDF t ht)
    obtain ⟨he,hbc,hbt⟩ := hb' t ht
    have hkc : kernelLevel t ≤ c := he ▸ hbc
    have hr : (kernelLevel t:ℝ) = t := by rw [←he,hbt]
    simpa only [hkEval t ht,conditionalDerivative_magnetization β hβ μ (kernelLevel t) c hkc,hr] using hh
  have hG (t : ℝ) (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
      HasDerivAt G (-parisiCDF μ t*k t) t := by
    rw [hkEval t ht]
    exact hasDerivAt_conditionalDerivativeMean β hβ μ P a c x ht (hCDF t ht)
  have hFC : Continuous F := continuous_conditionalProductMean β μ (X 0) P a c c x
  have hGC : Continuous G := continuous_conditionalDerivativeMean β hβ μ P a c x
  have hfi (q : Paper.Overlap) (hq : q ∈ Ioc a c) :
      F q-F a = ∫ t in (a:ℝ)..(q:ℝ), k t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.1.le hFC.continuousOn
      (fun t ht => hF t ⟨ht.1,ht.2.trans_le hq.2⟩) (hk.intervalIntegrable a q)
  have hgInt : IntervalIntegrable (fun t => -parisiCDF μ t*k t) volume (a:ℝ) (c:ℝ) :=
    (intervalIntegrable_const (c := K)).mono_fun'
      (((parisiCDF_measurable μ).neg).mul hk.measurable).aestronglyMeasurable (.of_forall fun t => by
        change ‖-parisiCDF μ t*k t‖ ≤ K
        rw [norm_mul,norm_neg,Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ t)).trans (hkb t))
  have hgi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hGC.continuousOn hG hgInt
  simp_rw [neg_mul,intervalIntegral.integral_neg] at hgi
  have hf := profileStieltjes_increment μ a c hac (fun t => F t) k hk.measurable hK hkb hfi
  have hP₁M (q : Paper.Overlap) (y : ℝ) :=
    conditionalDerivative_gradientSquare_self β hβ μ q y
  have hP₀M (q : Paper.Overlap) (y : ℝ) :=
    conditionalMoment_gradientSquare_self β hβ μ q y
  have hMF (q : Paper.Overlap) (hq : q ∈ Ioc a c) : F q = pairMarkMoment β μ a c q x :=
    pairMarkMoment_eval β hβ μ a c q hq.1.le hq.2 x
  have hFa : F a = scalarMagnetization β μ a x*conditionalMoment β μ gradientSquare a c x := by
    change conditionalProductMean β μ (X 0) P a c c x a = _
    rw [pairMarkMoment_eval β hβ μ a c a le_rfl hac,pairMarkMoment]
    have hh : Continuous (fun z : ℝ => (a,c,z)) := by fun_prop
    have hm : Continuous (fun z : ℝ => (a,z)) := by fun_prop
    exact compactTransition_self β hβ μ a
      (((continuous_scalarMagnetization β μ).comp hm).mul
        ((continuous_conditionalMoment β μ gradientSquare).comp hh)).measurable x
  have hFc : F c = compactTransition β μ a c (fun y => scalarMagnetization β μ c y^3) x := by
    change conditionalProductMean β μ (X 0) P a c c x c = _
    rw [pairMarkMoment_eval β hβ μ a c c hac le_rfl,pairMarkMoment]
    congr 1
    ext y
    rw [hP₀M]
    ring
  have hGa : G a = conditionalDerivative β μ gradientSquare a c x := by
    change conditionalDerivativeMean β μ P a c x a = _
    rw [conditionalDerivativeMean_eval β μ P a c a le_rfl hac]
    have hh : Continuous (fun z : ℝ => (a,c,z)) := by fun_prop
    exact compactTransition_self β hβ μ a
      ((continuous_conditionalDerivative β hβ μ P).comp hh).measurable x
  have hGc : G c = compactTransition β μ a c (fun y => 2*scalarMagnetization β μ c y*parisiHessian β μ (c,y)) x := by
    change conditionalDerivativeMean β μ P a c x c = _
    rw [conditionalDerivativeMean_eval β μ P a c c hac le_rfl]
    exact congrArg (fun T => compactTransition β μ a c T x) (funext (hP₁M c))
  have heq : (∫ b in Ioc a c, F b ∂(μ:Measure Paper.Overlap)) =
      ∫ b in Ioc a c, pairMarkMoment β μ a c b x ∂(μ:Measure Paper.Overlap) :=
    setIntegral_congr_fun measurableSet_Ioc hMF
  rw [heq,hFa,hFc] at hf
  rw [hGa,hGc] at hgi
  linarith only [hf,hgi]

end
end SKSharp.Scalar
