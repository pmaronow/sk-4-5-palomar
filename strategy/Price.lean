module
public import Interval
public import LowerBudget
public import QuantitativeFollowup.ScalarTransportFunctionalBasics

@[expose] public section

open MeasureTheory Set FRSB SKUpper HexagonPaper QuantitativeFollowup
namespace SKSharp.Scalar
noncomputable section

variable {β B l L δ s : ℝ} {μ : Paper.ParisiMeasure}

def residual (β : ℝ) (μ : Paper.ParisiMeasure) (u : ℝ) := Gamma β μ u - u

theorem residualContinuous (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
    ContinuousOn (residual β μ) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_Gamma β hβ.ne' μ).sub continuousOn_id

theorem residualBound (β : ℝ) (μ : Paper.ParisiMeasure) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |residual β μ t| ≤ 1 := by
  unfold residual
  exact abs_le.mpr ⟨by linarith [scalarGamma_nonneg β μ t,ht.2],
    by linarith [scalarGamma_le_one β μ t ht,ht.1]⟩

theorem supportPrice (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
    scalarExcess β μ ≤ β^2/2 * (∫ u in (0:ℝ)..1, residual β μ u *
      (Paper.parisiCDF μ u - Paper.parisiCDF (parisiMinimizer β 0) u)) := by
  let π := parisiMinimizer β 0
  have he : Paper.parisiPDEValue β 0 = Paper.parisiPDEFunctional β 0 π := by
    apply IsLeast.csInf_eq
    exact ⟨⟨π,rfl⟩,by rintro r ⟨ν,rfl⟩; exact isParisiMinimizer_selected β 0 ν⟩
  have hc := residualContinuous hβ μ
  have hi := hc.intervalIntegrable (μ := volume)
  have ha (ν : Paper.ParisiMeasure) :
      IntervalIntegrable (fun u => residual β μ u * Paper.parisiCDF ν u) volume 0 1 :=
    (Paper.parisiCDF_monotone ν).intervalIntegrable.continuousOn_mul hc
  have h := scalarParisiFunctional_convex_support β hβ.ne' μ π
  unfold scalarGammaTail QuantitativePaper.scalarParisiFunctional at h
  rw [Paper.parisiCDF_tail_pairing π (fun t => Gamma β μ t-t) hi.1,
    Paper.parisiCDF_tail_pairing μ (fun t => Gamma β μ t-t) hi.1] at h
  unfold scalarExcess
  simp only [he,mul_sub]
  rw [intervalIntegral.integral_sub (ha μ) (ha π)]
  unfold residual
  unfold π at *
  linarith only [h]

structure OnCell (μ : Paper.ParisiMeasure) (l L B δ : ℝ) : Prop where
  inside : Icc l (l+L) ⊆ Ioo (0:ℝ) 1
  continuous : ∀ u ∈ Icc l (l+L), ContinuousAt (Paper.parisiCDF μ) u
  increment : Paper.parisiCDF μ (l+L) - Paper.parisiCDF μ l ≤ B*L
  flat : ∃ p q : ℝ, ∀ u ∈ Icc l (l+L),
    |Paper.parisiCDF μ u - (p + q*(u-l))| ≤ B*δ*L

theorem localPrice (hβ : 1 < β) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : Paper.ParisiMeasure, ∀ l L δ : ℝ, 0 < L → L ≤ δ →
      OnCell μ l L B δ →
      |∫ x in (0:ℝ)..1, shape x * residual β μ (l+L*x)| ≤ K*δ*L^3 := by
  have hb := zero_lt_one.trans hβ
  obtain ⟨C,hc,hC⟩ := affine hβ hB
  obtain ⟨V,hv,hV⟩ := weightBound hb
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (seedCont.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨|M| *(C+V*B),by positivity,fun μ l L δ hL hd h => ?_⟩
  have ht : β^2 ∈ Icc (β^2/2) (β^2) := ⟨by nlinarith,le_rfl⟩
  have hi := h.inside.trans Ioo_subset_Icc_self
  obtain ⟨dG,dF,hI⟩ := derivatives hβ ht μ h.continuous hL h.inside 0
  have H := twice_by_parts (fun x _ => seedDeriv x) (fun x _ => seedDeriv2 x) dG dF
    (shapeCont.intervalIntegrable _ _) hI seedBoundary
  simp only [response,scalarVarianceGamma,Real.sqrt_sq hb.le,add_zero] at H
  unfold residual
  rw [H]
  obtain ⟨a,b,ha⟩ := hC _ ht μ l L hL hi h.increment
  obtain ⟨p,q,hp⟩ := h.flat
  let w := weight (β^2) μ l
  let A := L^2*(a-w*p)
  let D := L^3*(b-w*q)
  have hw : |w| ≤ V := hV _ ht μ l (hi (left_mem_Icc.mpr (by linarith)))
  have hs : IntervalIntegrable (fun x => seed x*(A+D*x)) volume 0 1 :=
    (seedCont.mul (continuous_const.add (continuous_const.mul continuous_id'))).intervalIntegrable _ _
  have hs' := intervalIntegral.integral_sub (hI.continuousOn_mul seedCont.continuousOn) hs
  rw [seedAffine,sub_zero] at hs'
  rw [← hs']
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := |M| *(C+V*B)*δ*L^3) ?_).trans_eq (by norm_num)
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  have hx' := Ioc_subset_Icc_self hx
  have hu := segment (l := l) hL.le hx'
  let u := l+L*x
  let E := curvature (β^2) μ u - (a+b*(u-l)-w*Paper.parisiCDF μ u)
  let F := Paper.parisiCDF μ u - (p+q*(u-l))
  have e : |E - w*F| ≤ C*L^2 + V*(B*δ*L) := by
    refine (abs_sub _ _).trans (add_le_add (ha _ hu) ?_)
    rw [abs_mul]
    exact mul_le_mul hw (hp _ hu) (abs_nonneg _) hv
  rw [← mul_sub,show L^2 * curvature (β^2) μ (l+L*x) - (A+D*x) = L^2*(E-w*F) by
    unfold E F u A D; ring,norm_mul,norm_mul,Real.norm_eq_abs (L^2),abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs (E-w*F)]
  have hδ := hL.trans_le hd
  refine (mul_le_mul ((hM x hx').trans (le_abs_self _))
    (mul_le_mul_of_nonneg_left e (sq_nonneg L)) (by positivity) (abs_nonneg _)).trans ?_
  have h₀ : C*L^2 ≤ C*δ*L := by nlinarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ C*L)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add h₀ le_rfl) (sq_nonneg L)) (abs_nonneg M)).trans_eq (by ring)

def pulse (l L δ σ u : ℝ) := σ*δ*L*cutShape ((u-l)/L)

theorem pulseZero {u σ : ℝ} (hL : 0 < L) (hu : u ∉ Ioo l (l+L)) :
    pulse l L δ σ u = 0 := by
  unfold pulse cutShape
  rcases le_or_gt u l with h|h
  · rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) hL.le)),shapeBoundary.1,mul_zero]
  · have hx : l+L ≤ u := le_of_not_gt fun hh => hu ⟨h,hh⟩
    rw [min_eq_left ((one_le_div hL).mpr (by linarith)),max_eq_right zero_le_one,
      shapeBoundary.2.1,mul_zero]

theorem pulseCont (l L δ σ : ℝ) : Continuous (pulse l L δ σ) := by
  apply continuous_const.mul
  exact shapeCont.comp (show Continuous (fun u => max 0 (min 1 ((u-l)/L))) by fun_prop)

theorem pairPulse {σ : ℝ} (f : ℝ → ℝ) (hL : 0 < L)
    (hi : Icc l (l+L) ⊆ Ioo (0:ℝ) 1) :
    (∫ u in (0:ℝ)..1, f u * pulse l L δ σ u) =
    σ*δ*L^2 * ∫ x in (0:ℝ)..1, shape x * f (l+L*x) := by
  let F := fun u => f u * pulse l L δ σ u
  have hs : Function.support F ⊆ Ioo l (l+L) := by
    intro u hu
    by_contra hx
    exact hu (by unfold F; rw [pulseZero hL hx,mul_zero])
  have h := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) F hL.ne' l
  simp only [mul_zero,mul_one,add_zero,smul_eq_mul] at h
  change (∫ u in (0:ℝ)..1, F u) = _
  rw [intervalIntegral.integral_eq_integral_of_support_subset
      ((hs.trans Ioo_subset_Icc_self).trans (hi.trans Ioo_subset_Ioc_self)),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hs.trans Ioo_subset_Ioc_self)]
  have he : (∫ x in (0:ℝ)..1, F (l+L*x)) =
      σ*δ*L * ∫ x in (0:ℝ)..1, shape x * f (l+L*x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [F,pulse,cutShape]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hL.ne',
      min_eq_right hx.2, max_eq_right hx.1]
    ring
  rw [← mul_inv_cancel_left₀ hL.ne' (∫ u in l..l+L, F u),← h,he]
  ring

theorem totalPrice (hβ : 1 < β) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (left σ : Fin n → ℝ) (μ : Paper.ParisiMeasure)
      (L δ s : ℝ), 0 < L → L ≤ δ → n*L ≤ 1 → 0 ≤ s →
      (∀ i, |σ i| = 1) →
      (∀ i, OnCell μ (left i) L B δ) →
      (∀ u ∈ Icc (0:ℝ) 1,
        |Paper.parisiCDF μ u - Paper.parisiCDF (parisiMinimizer β 0) u -
          ∑ i, pulse (left i) L δ (σ i) u| ≤ s) →
      scalarExcess β μ ≤ K*(s + δ^2*L^4) := by
  have hb := zero_lt_one.trans hβ
  obtain ⟨C,hc,hC⟩ := localPrice hβ hB
  refine ⟨β^2/2*(1+C),by positivity,fun {n} left σ μ L δ s hL hd hn hs hσ h happrox => ?_⟩
  have hδ := hL.trans_le hd
  let f := residual β μ
  let P := fun i u => f u * pulse (left i) L δ (σ i) u
  let R := fun u => f u * (Paper.parisiCDF μ u - Paper.parisiCDF (parisiMinimizer β 0) u)
  have hf : ContinuousOn f (uIcc (0:ℝ) 1) := residualContinuous hb μ
  have hi (i : Fin n) : IntervalIntegrable (P i) volume 0 1 :=
    (hf.mul (pulseCont _ _ _ _).continuousOn).intervalIntegrable
  have hr : IntervalIntegrable R volume 0 1 :=
    ((Paper.parisiCDF_monotone μ).intervalIntegrable.sub
      (Paper.parisiCDF_monotone _).intervalIntegrable).continuousOn_mul hf
  have hi' : IntervalIntegrable (fun u => ∑ i, P i u) volume 0 1 :=
    (continuousOn_finsetSum _ (fun i _ => hf.mul (pulseCont _ _ _ _).continuousOn)).intervalIntegrable
  have he : (∫ u in (0:ℝ)..1, R u - ∑ i, P i u) ≤ s := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := s) ?_).trans_eq (by norm_num)
    intro u hu
    rw [uIoc_of_le zero_le_one] at hu
    have hu' := Ioc_subset_Icc_self hu
    unfold R P
    rw [← Finset.mul_sum,← mul_sub,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (residualBound β μ hu') (happrox u hu') (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [intervalIntegral.integral_sub hr hi',intervalIntegral.integral_finsetSum (fun i _ => hi i)] at he
  have hp (i : Fin n) : (∫ u in (0:ℝ)..1, P i u) ≤ L*(C*δ^2*L^4) := by
    unfold P
    rw [pairPulse f hL (h i).inside]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_mul,hσ,abs_of_pos hδ,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hC μ (left i) L δ hL hd (h i))
      (by positivity : 0 ≤ 1*δ*L^2)).trans_eq (by ring)
  have ht : (∑ i, ∫ u in (0:ℝ)..1, P i u) ≤ C*δ^2*L^4 := by
    apply (Finset.sum_le_sum fun i _ => hp i).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hn
  refine (supportPrice hb μ).trans ?_
  rw [mul_assoc (β^2/2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ u in (0:ℝ)..1, R u) ≤ _
  linarith only [he,ht,mul_nonneg hc hs,show 0 ≤ δ^2*L^4 by positivity]

end
end SKSharp.Scalar
