module
public import Curvature
public import Scalar

@[expose] public section

open MeasureTheory Set FRSB SKUpper HexagonPaper
namespace SKSharp.Scalar
noncomputable section

variable {β d B l L r M : ℝ}

theorem multiplierLip (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |scalarVarianceK d μ t - scalarVarianceK d μ s| ≤ K * |t-s| := by
  let p : MomentPolynomial := MvPolynomial.X 1 ^ 2
  obtain ⟨K,hk,h⟩ := momentLip hβ p
  refine ⟨β^2*K,by positivity,fun d hd μ s hs t ht => ?_⟩
  have he : scalarVarianceK d μ = fun u => d*moment (Real.sqrt d) μ p u := by
    funext u
    simp only [scalarVarianceK,curvatureMoment2,moment,momentPolynomialValue,p,map_pow,
      MvPolynomial.eval_X,C]
  have hd' : 0 ≤ d := le_trans (by positivity) hd.1
  rw [he,← mul_sub,abs_mul,abs_of_nonneg hd',mul_assoc]
  exact mul_le_mul hd.2 (h d hd μ s hs t ht) (abs_nonneg _) (sq_nonneg _)

def response (d : ℝ) (μ : Paper.ParisiMeasure) (l L a : ℝ) (x : ℝ) :=
  scalarVarianceGamma d μ (l+L*x) - (l+L*x) + a

def localCDF (μ : Paper.ParisiMeasure) (l L x : ℝ) := Paper.parisiCDF μ (l+L*x)

theorem segment (hL : 0 ≤ L) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    l+L*x ∈ Icc l (l+L) := by
  exact ⟨le_add_of_nonneg_right (mul_nonneg hL hx.1),
    add_le_add le_rfl (mul_le_of_le_one_right hL hx.2)⟩

theorem localInt (μ : Paper.ParisiMeasure) (l : ℝ) (hL : 0 ≤ L) :
    IntervalIntegrable (localCDF μ l L) volume 0 1 := by
  have h : Monotone (localCDF μ l L) := fun _ _ hxy =>
    Paper.parisiCDF_monotone μ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hL))
  exact h.intervalIntegrable

theorem derivatives (hβ : 1 < β) (hd : d ∈ Icc (β^2/2) (β^2))
    (μ : Paper.ParisiMeasure) (hc : ∀ t ∈ Icc l (l+L), ContinuousAt (Paper.parisiCDF μ) t)
    (hL : 0 < L) (hi : Icc l (l+L) ⊆ Ioo (0:ℝ) 1) (a : ℝ) :
    let F := fun x => (scalarVarianceK d μ (l+L*x)-1)*L
    let H := fun x => L^2*curvature d μ (l+L*x)
    (∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (response d μ l L a) (F x) x) ∧
    (∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt F (H x) x) ∧
    IntervalIntegrable H volume 0 1 := by
  have hγ := (actualCurvatureActualSpeedJets β hβ d hd μ).2.2.2.2
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have hθ := (Real.sqrt_pos.mpr hd').ne'
  have hk (t : ℝ) (ht : t ∈ Icc l (l+L)) :
      HasDerivAt (scalarVarianceK d μ) (curvature d μ t) t := by
    rw [funext (scalarVarianceK_eq_GammaPrime d hd' μ)]
    obtain ⟨hD,hC⟩ := (actualCurvatureCurvatureInterval β hβ d hd μ).1 t
      (Ioo_subset_Icc_self (hi ht))
    have h := hasDerivAt_GammaPrime_of_continuousAt_CDF (Real.sqrt d) hθ μ (hi ht) (hc t ht)
    rw [show Real.sqrt d ^ 4 = d^2 by rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hd'.le],
      integral_sub hD (hC.const_mul _),integral_const_mul] at h
    exact h
  have hφ (x : ℝ) : HasDerivAt (fun z => l+L*z) L x := by
    simpa using ((hasDerivAt_id' x).const_mul L).const_add l
  have hm (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : l+L*x ∈ Ioo (0:ℝ) 1 :=
    hi (segment hL.le (by rwa [uIcc_of_le zero_le_one] at hx))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h := ((hγ _ (Ioo_subset_Icc_self (hm x hx))).2.hasDerivAt
      (Icc_mem_nhds (hm x hx).1 (hm x hx).2))
    convert! (((h.comp x (hφ x)).sub (hφ x)).add_const a) using 1
    ring
  · intro x hx
    convert! ((((hk _ (segment hL.le (by rwa [uIcc_of_le zero_le_one] at hx))).comp x (hφ x)).sub_const 1).mul_const L) using 1
    unfold curvature
    ring
  · have hA : ContinuousOn (actualScalarCurvatureA d μ) (Icc (0:ℝ) 1) :=
      continuousOn_integral_jetProcess_pow _ hθ μ 2 2
    have hB : ContinuousOn (actualScalarCurvatureB d μ) (Icc (0:ℝ) 1) :=
      continuousOn_integral_jetProcess_pow _ hθ μ 1 3
    have hi' := hi.trans Ioo_subset_Icc_self
    have hu : ContinuousOn (curvature d μ) (Icc l (l+L)) :=
      continuousOn_const.mul ((hA.mono hi').sub ((continuousOn_const.mul
        (show ContinuousOn (Paper.parisiCDF μ) (Icc l (l+L)) from fun t ht =>
          (hc t ht).continuousWithinAt)).mul (hB.mono hi')))
    exact (continuousOn_const.mul (hu.comp
      (show ContinuousOn (fun x => l+L*x) (uIcc (0:ℝ) 1) by fun_prop)
      (fun x hx => segment hL.le (by rwa [uIcc_of_le zero_le_one] at hx)))).intervalIntegrable

def ProjectionBound (β B C : ℝ) : Prop :=
  ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ContinuousOn (Paper.parisiCDF μ) (Icc (0:ℝ) 1) →
      ∀ l L r : ℝ, 0 < r → r ≤ L → C*L ≤ 1 → L^4 ≤ r^3 →
        Icc l (l+L) ⊆ Ioo (0:ℝ) 1 →
        Paper.parisiCDF μ (l+L) - Paper.parisiCDF μ l ≤ B*L →
        ∀ a : ℝ, (∫ x in (0:ℝ)..1, |response d μ l L a x|) ≤ B*r^3 →
          L^2 * |projection (localCDF μ l L)| ≤ C*r^3

theorem oneProfile (hβ : 1 < β) (hB : 0 ≤ B) (hm : ShapeBound M) :
    ∃ C : ℝ, 0 < C ∧ ProjectionBound β B C := by
  obtain ⟨P,hp,hP⟩ := multiplierLip (zero_lt_one.trans hβ)
  obtain ⟨K,hk,hK⟩ := affine hβ hB
  have hM := hm.pos
  let C := 1+4*P+48*B+4*M*(B+K)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun d hd μ hc l L r hr hrL hs he hi ha a ho => ?_⟩
  have hL := hr.trans_le hrL
  have hi' : Icc l (l+L) ⊆ Icc (0:ℝ) 1 := hi.trans Ioo_subset_Icc_self
  have hc₀ : 1 + 4*P + 48*B ≤ C := le_add_of_nonneg_right (by positivity)
  have hs' := (mul_le_mul_of_nonneg_right hc₀ hL.le).trans hs
  have hL1 : L ≤ 1 := by linarith [mul_nonneg hp hL.le,mul_nonneg hB hL.le]
  obtain ⟨dG,dF,hI⟩ := derivatives hβ hd μ
    (fun t ht => hc.continuousAt (Icc_mem_nhds (hi ht).1 (hi ht).2)) hL hi a
  have hF : IntervalIntegrable (fun x => (scalarVarianceK d μ (l+L*x)-1)*L) volume 0 1 :=
    (show ContinuousOn (fun x => (scalarVarianceK d μ (l+L*x)-1)*L)
    (uIcc (0:ℝ) 1) from fun x hx =>
      (dF x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have ho' : B*r^3 ≤ L/48 := by
    have hu : r^3 ≤ L^2 := (pow_le_pow_left₀ hr.le hrL 3).trans
      (pow_le_pow_of_le_one hL.le hL1 (by decide : 2 ≤ 3))
    have hv : 48*B*L ≤ 1 := by linarith [mul_nonneg hp hL.le]
    linarith only [mul_le_mul_of_nonneg_left hu hB, mul_le_mul_of_nonneg_right hv hL.le]
  obtain ⟨x,hx,hx'⟩ := slopeTest hL dG hF (ho.trans ho')
  have hleft : 1/2 ≤ scalarVarianceK d μ l := by
    have hu := hP d hd μ l (hi' (left_mem_Icc.mpr (by linarith))) (l+L*x) (hi' (segment hL.le hx))
    have hv : |l+L*x-l| ≤ L := by
      rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hL.le hx.1)]
      exact mul_le_of_le_one_right hL.le hx.2
    have ht : P*L ≤ 1/4 := by linarith [mul_nonneg hB hL.le]
    have hx'' : -(1/4) < scalarVarianceK d μ (l+L*x)-1 := by
      apply (mul_lt_mul_iff_left₀ hL).mp
      linarith only [hx']
    linarith only [hx'',(le_abs_self _).trans
      (hu.trans ((mul_le_mul_of_nonneg_left hv hp).trans ht))]
  have hw := coefficient (show 1/2 ≤ d by linarith [hd.1,one_le_pow₀ hβ.le (n := 2)])
    μ (hi' (left_mem_Icc.mpr (by linarith))) hleft
  obtain ⟨z,y,happ⟩ := hK d hd μ l L hL hi' ha
  have hu := projectCDF (a := L^2*z) (b := L^3*y) (K := K)
    hm hw dG dF hI (localInt μ l hL.le) (by
      intro t ht
      have h := mul_le_mul_of_nonneg_left (happ (l+L*t) (segment hL.le ht)) (sq_nonneg L)
      rw [← abs_of_nonneg (sq_nonneg L),← abs_mul] at h
      simp only [abs_of_nonneg (sq_nonneg L)] at h
      unfold localCDF
      convert! h using 1
      · congr 1
        ring
      · ring)
  refine hu.trans ((mul_le_mul_of_nonneg_left
    (add_le_add ho (mul_le_mul_of_nonneg_left he hk)) (by positivity)).trans ?_)
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end
end SKSharp.Scalar
