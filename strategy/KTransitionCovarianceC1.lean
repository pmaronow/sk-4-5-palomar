module
public import KShortCovariance
public import FRSB.BrownianCrossRemainder

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem payoff_linear_error {f f' : ℝ → ℝ} {K : ℝ≥0}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hK : LipschitzWith K f') (x y : ℝ) :
    |f y-f x-f' x*(y-x)| ≤ K*(y-x)^2 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f f' hxy hc.continuousOn (fun z _ => hd z)
    have hf := (eq_div_iff (sub_pos.mpr hxy).ne').mp h
    rw [←hf,←sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    have hd' := hK.dist_le_mul z x
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1.le)] at hd'
    exact ((mul_le_mul_of_nonneg_right (hd'.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hz.2.le x) K.coe_nonneg)) (sub_nonneg.mpr hxy.le))).trans_eq (by ring)
  · simp
  · have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f f' hyx hc.continuousOn (fun z _ => hd z)
    have hf := (eq_div_iff (sub_pos.mpr hyx).ne').mp h
    have he : f y-f x-f' x*(y-x) = (f' x-f' z)*(x-y) := by linarith only [hf]
    rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr hyx.le)]
    have hd' := hK.dist_le_mul x z
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.2.le)] at hd'
    exact ((mul_le_mul_of_nonneg_right (hd'.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hz.1.le x) K.coe_nonneg)) (sub_nonneg.mpr hyx.le))).trans_eq (by ring)

private theorem payoff_lip_of_deriv_bound {F F₁ : ℝ → ℝ} {B : ℝ≥0}
    (hF : ∀ x, HasDerivAt F (F₁ x) x) (hB : ∀ x, ‖F₁ x‖ ≤ B) : LipschitzWith B F := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hF x).differentiableAt)
  intro x
  change ‖deriv F x‖ ≤ (B:ℝ)
  rw [(hF x).deriv]
  exact hB x

theorem transition_covariance_C1_quadratic (β : ℝ) (hβ : β ≠ 0) (B L : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
      (F F₁ G G₁ : ℝ → ℝ) (_hF : ∀ x, HasDerivAt F (F₁ x) x) (_hG : ∀ x, HasDerivAt G (G₁ x) x),
      LipschitzWith L F₁ → LipschitzWith L G₁ → (∀ x, ‖F₁ x‖ ≤ B) → (∀ x, ‖G₁ x‖ ≤ B) →
      ∀ A₀ B₀ : ℝ, (∀ x, ‖F x‖ ≤ A₀) → (∀ x, ‖G x‖ ≤ B₀) → ∀ x : ℝ,
      let δ := (b:ℝ)-a
      |scalarTransitionExpectation β μ a b hab (F*G) x-
        scalarTransitionExpectation β μ a b hab F x*scalarTransitionExpectation β μ a b hab G x-
        β^2*δ*F₁ x*G₁ x| ≤ K*δ*Real.sqrt δ := by
  let D := β^2
  let C := 2*(L:ℝ)*(1+D^2)+(B:ℝ)*D
  let K := C*B*(2*brownianCrossRemainderConstant β+D*(1+D))+(C*(1+D))^2
  have hD : 0 ≤ D := sq_nonneg β
  have hC : 0 ≤ C := by unfold C; positivity
  have hBC : 0 ≤ brownianCrossRemainderConstant β := by unfold brownianCrossRemainderConstant; positivity
  refine ⟨K,by unfold K; positivity,?_⟩
  intro μ a b hab F F₁ G G₁ hF hG hLF hLG hbF hbG A₀ B₀ hA₀ hB₀ x
  let δ := (b:ℝ)-a
  let t := δ.toNNReal
  have hδ : 0 ≤ δ := sub_nonneg.mpr (show (a:ℝ) ≤ b from hab)
  have hδ₁ : δ ≤ 1 := by unfold δ; linarith only [b.property.2,a.property.1]
  have ht : (t:ℝ) = δ := Real.coe_toNNReal _ hδ
  let Y := canonicalParisiRestartState β x μ a a.property.1 t
  let N (ω : Paper.BrownianSample) := β*(canonicalBrownian t ω-canonicalBrownian 0 ω)
  let A (ω : Paper.BrownianSample) := F (Y ω)-F x
  let S (ω : Paper.BrownianSample) := G (Y ω)-G x
  let R (ω : Paper.BrownianSample) := δ+(N ω)^2
  have hLaw := hasLaw_scaledBrownian_increment β 0 t zero_le
  have hNint : Integrable N canonicalBrownianMeasure := (hLaw.hasGaussianLaw.memLp_two).integrable (by norm_num)
  have hN2int : Integrable (fun ω => (N ω)^2) canonicalBrownianMeasure := hLaw.hasGaussianLaw.memLp_two.integrable_sq
  have hNmean : (∫ ω, N ω ∂canonicalBrownianMeasure) = 0 := by
    change (∫ ω, β*(canonicalBrownian t ω-canonicalBrownian 0 ω) ∂canonicalBrownianMeasure) = 0
    rw [hLaw.integral_eq,integral_id_gaussianReal]
  have hN₂ : (∫ ω, (N ω)^2 ∂canonicalBrownianMeasure) = D*δ := by
    simpa only [ht,NNReal.coe_zero,sub_zero,D,N] using integral_square_scaledBrownian_increment β 0 t zero_le
  have hRint : Integrable R canonicalBrownianMeasure := (integrable_const δ).add hN2int
  have hRmean : (∫ ω, R ω ∂canonicalBrownianMeasure) = δ*(1+D) := by
    unfold R
    rw [integral_add (integrable_const _) hN2int,hN₂,integral_const,probReal_univ,one_smul]
    ring
  have hdisp (ω : Paper.BrownianSample) : |Y ω-x-N ω| ≤ D*δ := by
    let g (s : ℝ) := parisiCDF μ (a+s)*parisiGradient β μ
      (a+s,canonicalParisiRestartState β x μ a a.property.1 s.toNNReal ω)
    have h : Y ω = x+N ω+D*(∫ s in (0:ℝ)..δ, g s) := by
      simpa only [N,canonicalBrownian_zero,sub_zero,ht,D,g,Y] using
        canonicalParisiRestartState_integral_equation β x μ a a.property.1 t (ht ▸ hδ₁) ω
    rw [h,show x+N ω+D*(∫ s in (0:ℝ)..δ, g s)-x-N ω =
      D*(∫ s in (0:ℝ)..δ, g s) by ring]
    rw [abs_mul,abs_of_nonneg hD,←Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ hD
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by
      rw [sub_zero,abs_of_nonneg hδ,one_mul])
    intro s _
    dsimp only [g]
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one _ _)).trans
      (norm_parisiGradient_le_one _ _ _)
  have hdisp' (ω : Paper.BrownianSample) : |Y ω-x| ≤ |N ω|+D*δ := by
    have h := (abs_add_le (N ω) (Y ω-x-N ω)).trans (add_le_add_right (hdisp ω) _)
    rwa [show N ω+(Y ω-x-N ω)=Y ω-x by ring] at h
  have hbound {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hL : LipschitzWith L f')
      (hb : ∀ x, ‖f' x‖ ≤ B) (ω : Paper.BrownianSample) :
      |(f (Y ω)-f x)-f' x*N ω| ≤ C*R ω := by
    have hA := payoff_linear_error hd hL x (Y ω)
    have he : (f (Y ω)-f x)-f' x*N ω = (f (Y ω)-f x-f' x*(Y ω-x)) + f' x*(Y ω-x-N ω) := by ring
    have hDx : |f' x| ≤ B := by simpa only [Real.norm_eq_abs] using hb x
    have hδsq : δ^2 ≤ δ := pow_le_of_le_one hδ hδ₁ (by norm_num)
    have hdispsq : (Y ω-x)^2 ≤ 2*(N ω)^2+2*D^2*δ := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (hdisp' ω) 2
      rw [sq_abs] at hpow
      nlinarith only [hpow,sq_nonneg (|N ω|-D*δ),sq_abs (N ω),mul_le_mul_of_nonneg_left hδsq (sq_nonneg D)]
    rw [he]
    have hp : |f' x*(Y ω-x-N ω)| ≤ (B:ℝ)*(D*δ) := by
      rw [abs_mul]
      exact mul_le_mul hDx (hdisp ω) (abs_nonneg _) B.coe_nonneg
    have hL0 := L.coe_nonneg
    refine (abs_add_le _ _).trans ((add_le_add hA hp).trans ?_)
    dsimp only [C,R]
    nlinarith only [mul_le_mul_of_nonneg_left hdispsq hL0,mul_nonneg hL0 hδ,
      mul_nonneg (mul_nonneg hL0 (sq_nonneg D)) (sq_nonneg (N ω)),
      mul_nonneg (mul_nonneg B.coe_nonneg hD) (sq_nonneg (N ω))]
  have hSm (ω : Paper.BrownianSample) : |S ω| ≤ B*(|N ω|+D*δ) := by
    have h := (payoff_lip_of_deriv_bound hG hbG).dist_le_mul (Y ω) x
    rw [Real.dist_eq,Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdisp' ω) B.coe_nonneg)
  have hAF := hbound hF hLF hbF
  have hSG := hbound hG hLG hbG
  have hY : Measurable Y := (stronglyAdapted_canonicalParisiRestartState β x μ a a.property.1 t).measurable.mono
    (canonicalBrownianFiltration.le _) le_rfl
  have hmF : Measurable (fun ω => F (Y ω)) :=
    (continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt).measurable.comp hY
  have hmG : Measurable (fun ω => G (Y ω)) :=
    (continuous_iff_continuousAt.mpr fun y => (hG y).continuousAt).measurable.comp hY
  have hiF : Integrable (fun ω => F (Y ω)) canonicalBrownianMeasure :=
    (integrable_const A₀).mono' hmF.aestronglyMeasurable (.of_forall fun ω => hA₀ _)
  have hiG : Integrable (fun ω => G (Y ω)) canonicalBrownianMeasure :=
    (integrable_const B₀).mono' hmG.aestronglyMeasurable (.of_forall fun ω => hB₀ _)
  have hiA : Integrable A canonicalBrownianMeasure := hiF.sub (integrable_const _)
  have hiS : Integrable S canonicalBrownianMeasure := hiG.sub (integrable_const _)
  have hiFG : Integrable (fun ω => F (Y ω)*G (Y ω)) canonicalBrownianMeasure :=
    (integrable_const (A₀*B₀)).mono' (hmF.mul hmG).aestronglyMeasurable (.of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul (hA₀ _) (hB₀ _) (norm_nonneg _) ((norm_nonneg (F x)).trans (hA₀ x)))
  have hiAS : Integrable (fun ω => A ω*S ω) canonicalBrownianMeasure := by
    have he : (fun ω => A ω*S ω) =
      fun ω => F (Y ω)*G (Y ω)-F x*G (Y ω)-G x*F (Y ω)+F x*G x := by
      funext ω
      unfold A S
      ring
    rw [he]
    exact (((hiFG.sub (hiG.const_mul _)).sub (hiF.const_mul _)).add (integrable_const _))
  have hMeans {f : Paper.BrownianSample → ℝ} {v : ℝ} (hi : Integrable f canonicalBrownianMeasure)
      (hb : ∀ ω, |f ω-v*N ω| ≤ C*R ω) : |∫ ω, f ω ∂canonicalBrownianMeasure| ≤ C*δ*(1+D) := by
    have hh := integral_sub hi (hNint.const_mul v)
    rw [integral_const_mul,hNmean,mul_zero,sub_zero] at hh
    rw [←hh,←Real.norm_eq_abs]
    have hnorm := norm_integral_le_integral_norm (f := fun ω => f ω-v*N ω) (μ := canonicalBrownianMeasure)
    rw [show (fun ω => ‖f ω-v*N ω‖) = fun ω => |f ω-v*N ω| from funext fun ω => Real.norm_eq_abs _] at hnorm
    exact hnorm.trans ((integral_mono ((hi.sub (hNint.const_mul _)).abs) (hRint.const_mul C) hb).trans_eq (by
      rw [integral_const_mul,hRmean]; ring))
  have hmeanA := hMeans (f := A) hiA hAF
  have hmeanS := hMeans (f := S) hiS hSG
  let T (ω : Paper.BrownianSample) := A ω*S ω-F₁ x*G₁ x*(N ω)^2
  have hT (ω : Paper.BrownianSample) : |T ω| ≤ C*B*(2*(|N ω| * R ω)+D*δ*R ω) := by
    have he : T ω = (A ω-F₁ x*N ω)*S ω+F₁ x*N ω*(S ω-G₁ x*N ω) := by unfold T; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hF₁ : |F₁ x| ≤ B := by simpa only [Real.norm_eq_abs] using hbF x
    calc
      _ ≤ (C*R ω)*(B*(|N ω| + D*δ))+(B*|N ω|)*(C*R ω) :=
        add_le_add (mul_le_mul (hAF ω) (hSm ω) (abs_nonneg _) (by positivity [hC,show 0 ≤ R ω from add_nonneg hδ (sq_nonneg _)]))
          (mul_le_mul (mul_le_mul_of_nonneg_right hF₁ (abs_nonneg _)) (hSG ω) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hiT : Integrable T canonicalBrownianMeasure := hiAS.sub (hN2int.const_mul _)
  have hiNR : Integrable (fun ω => |N ω| * R ω) canonicalBrownianMeasure := by
    have h2 : MemLp N 2 canonicalBrownianMeasure := hLaw.hasGaussianLaw.memLp_two
    have h3 : MemLp N 3 canonicalBrownianMeasure := hLaw.hasGaussianLaw.memLp (by norm_num)
    have h₃ : Integrable (fun ω => |N ω|^3) canonicalBrownianMeasure := by
      simpa only [Real.norm_eq_abs] using h3.integrable_norm_pow'
    have he : (fun ω => |N ω| * R ω) = fun ω => |N ω| * δ+|N ω|^3 := by
      funext ω
      unfold R
      rw [←sq_abs (N ω)]
      ring
    rw [he]
    exact ((h2.integrable (by norm_num)).abs.mul_const _).add h₃
  have hNR : (∫ ω, |N ω| * R ω ∂canonicalBrownianMeasure) ≤ brownianCrossRemainderConstant β*δ*Real.sqrt δ := by
    simpa only [N,R,NNReal.coe_zero,sub_zero,ht] using
      integral_abs_scaledBrownian_cross_remainder β 0 t zero_le
  have hδsqrt : δ ≤ Real.sqrt δ :=
    Real.le_sqrt_of_sq_le (pow_le_of_le_one hδ hδ₁ (by norm_num))
  have hTmean : |∫ ω, T ω ∂canonicalBrownianMeasure| ≤ C*B*(2*brownianCrossRemainderConstant β+D*(1+D))*δ*Real.sqrt δ := by
    have h := integral_mono hiT.abs (((hiNR.const_mul 2).add (hRint.const_mul (D*δ))).const_mul (C*B)) hT
    rw [integral_const_mul] at h
    have he := integral_add (hiNR.const_mul (2:ℝ)) (hRint.const_mul (D*δ))
    simp only [Pi.add_apply] at h
    rw [he,integral_const_mul,integral_const_mul,hRmean] at h
    rw [←Real.norm_eq_abs]
    have hnorm := norm_integral_le_integral_norm (f := T) (μ := canonicalBrownianMeasure)
    simp only [Real.norm_eq_abs (T _)] at hnorm
    refine hnorm.trans ?_
    refine h.trans ?_
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hNR (by norm_num))
      (show D*δ*(δ*(1+D)) ≤ D*(1+D)*δ*Real.sqrt δ by
        nlinarith only [mul_le_mul_of_nonneg_left hδsqrt (show 0 ≤ D*(1+D)*δ by positivity)]))
      (mul_nonneg hC B.coe_nonneg)).trans_eq (by ring)
  have hcov (U V : ℝ) : (U-F x)*(V-G x)=U*V-F x*V-G x*U+F x*G x := by ring
  have heAS : (∫ ω, A ω*S ω ∂canonicalBrownianMeasure) =
      (∫ ω, F (Y ω)*G (Y ω) ∂canonicalBrownianMeasure)-F x*(∫ ω, G (Y ω) ∂canonicalBrownianMeasure)-
        G x*(∫ ω, F (Y ω) ∂canonicalBrownianMeasure)+F x*G x := by
    simp only [A,S,hcov]
    have h₁ := integral_add ((hiFG.sub (hiG.const_mul (F x))).sub (hiF.const_mul (G x)))
      (integrable_const (μ := canonicalBrownianMeasure) (F x*G x))
    have h₂ := integral_sub (hiFG.sub (hiG.const_mul (F x))) (hiF.const_mul (G x))
    have h₃ := integral_sub hiFG (hiG.const_mul (F x))
    simp only [Pi.sub_apply] at h₁ h₂ h₃
    rw [h₁,h₂,h₃,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  have heA : (∫ ω, A ω ∂canonicalBrownianMeasure) = (∫ ω, F (Y ω) ∂canonicalBrownianMeasure)-F x := by
    rw [show A = _ from rfl,integral_sub hiF (integrable_const _),integral_const,probReal_univ,one_smul]
  have heS : (∫ ω, S ω ∂canonicalBrownianMeasure) = (∫ ω, G (Y ω) ∂canonicalBrownianMeasure)-G x := by
    rw [show S = _ from rfl,integral_sub hiG (integrable_const _),integral_const,probReal_univ,one_smul]
  have heT : (∫ ω, T ω ∂canonicalBrownianMeasure) = (∫ ω, A ω*S ω ∂canonicalBrownianMeasure)-F₁ x*G₁ x*(D*δ) := by
    rw [show T = _ from rfl,integral_sub hiAS (hN2int.const_mul _),integral_const_mul,hN₂]
  rw [scalarTransition_eq_canonical β hβ μ a b hab F
    (continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt).measurable x,
    scalarTransition_eq_canonical β hβ μ a b hab G
      (continuous_iff_continuousAt.mpr fun y => (hG y).continuousAt).measurable x,
    scalarTransition_eq_canonical β hβ μ a b hab (F*G)
      ((continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt).mul
        (continuous_iff_continuousAt.mpr fun y => (hG y).continuousAt)).measurable x]
  change |(∫ ω, F (Y ω)*G (Y ω) ∂canonicalBrownianMeasure)-
      (∫ ω, F (Y ω) ∂canonicalBrownianMeasure)*(∫ ω, G (Y ω) ∂canonicalBrownianMeasure)-
      D*δ*F₁ x*G₁ x| ≤ K*δ*Real.sqrt δ
  have h := abs_sub (∫ ω, T ω ∂canonicalBrownianMeasure)
    ((∫ ω, A ω ∂canonicalBrownianMeasure)*(∫ ω, S ω ∂canonicalBrownianMeasure))
  have hex : (∫ ω, T ω ∂canonicalBrownianMeasure)-
      (∫ ω, A ω ∂canonicalBrownianMeasure)*(∫ ω, S ω ∂canonicalBrownianMeasure) =
      (∫ ω, F (Y ω)*G (Y ω) ∂canonicalBrownianMeasure)-
      (∫ ω, F (Y ω) ∂canonicalBrownianMeasure)*(∫ ω, G (Y ω) ∂canonicalBrownianMeasure)-D*δ*F₁ x*G₁ x := by
    rw [heT,heAS,heA,heS]
    ring
  rw [←hex]
  have hmeanProd : |(∫ ω, A ω ∂canonicalBrownianMeasure)*(∫ ω, S ω ∂canonicalBrownianMeasure)| ≤
      (C*δ*(1+D))*(C*δ*(1+D)) := by
    rw [abs_mul]
    exact mul_le_mul hmeanA hmeanS (abs_nonneg _) (by positivity)
  refine h.trans ((add_le_add hTmean hmeanProd).trans ?_)
  unfold K
  nlinarith only [mul_le_mul_of_nonneg_left hδsqrt (show 0 ≤ (C*(1+D))^2*δ by positivity)]

end
end SKSharp.Scalar
