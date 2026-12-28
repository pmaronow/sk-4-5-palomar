module
public import EnergyWindowLower

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 825000
set_option backward.isDefEq.respectTransparency false

def driftIncrement (D : Trial) (a b : Level) (ω : Path.Point D) : ℝ :=
  ∫ x in (a:ℝ)..(b:ℝ), physicalDrift D (realLevel x) ω

theorem driftIncrement_meas (D : Trial) (a b : Level) (hab : a ≤ b) : Measurable (driftIncrement D a b) := by
  let T : ℝ × Path.Point D → Level × Sample D := fun p => (realLevel p.1,p.2)
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hT : Measurable T := (he.comp measurable_fst).prodMk ((Path.measurable_sample D).comp measurable_snd)
  let F := fun p : Level × Sample D => measureScoreDrift D.profile.val D.β (oldTime D) (oldTimeBound D) p.1 p.2
  have hF : Measurable F := measurable_uncurry_measureScoreDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hM : Measurable (F ∘ T) := hF.comp hT
  have h : Measurable (fun p : ℝ × Path.Point D => physicalDrift D (realLevel p.1) p.2) := by
    simpa only [Function.comp_def,F,T,measureScoreDrift_physical] using hM
  unfold driftIncrement
  simp only [intervalIntegral.integral_of_le hab]
  exact h.stronglyMeasurable.integral_prod_left'.measurable

theorem driftIncrement_bound (D : Trial) (a b : Level) (hab : a ≤ b) (ω : Path.Point D) :
    ‖driftIncrement D a b ω‖ ≤ scoreSourceComponentBound D.N D.β (oldTime D)*((b:ℝ)-(a:ℝ)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(a:ℝ)) (b:=(b:ℝ))
    (f:=fun x => physicalDrift D (realLevel x) ω) (C:=scoreSourceComponentBound D.N D.β (oldTime D)) (fun x _ =>
      (measureScoreDrift_physical D (realLevel x) ω) ▸ measureScoreDrift_bound D.profile.val D.β
        (oldTime D) (oldTimeBound D) (realLevel x) ω)
  simpa only [driftIncrement,abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b from hab))] using h

private theorem integrable_bounded_product {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {F G : Ω → ℝ} (hFm : Measurable F) (hGm : Measurable G) {B C : ℝ} (hB : 0 ≤ B)
    (hF : ∀ ω, ‖F ω‖ ≤ B) (hG : ∀ ω, ‖G ω‖ ≤ C) : Integrable (fun ω => F ω*G ω) Q := by
  refine Integrable.of_bound (hFm.mul hGm).aestronglyMeasurable (B*C) (.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (hF ω) (hG ω) (norm_nonneg _) hB

theorem windowEnergy_tested (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {η v c : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hc : 0 < c) (a b : Level) (hab : a ≤ b) (hCDF : v ≤ cdf D a) (n : ℕ) :
    2*v*lpNorm (energyIntegral D a b) ((n+2:ℕ):ENNReal) (Path.law D) ≤
      ((n:ℝ)+2)*lpNorm (windowError D η c a b) ((n+2:ℕ):ENNReal) (Path.law D) := by
  let Q := Path.law D
  let V := fun p : Path.Point D × ℝ => 2*v*energyRate D p.2 p.1
  let J := prefixIntegral V a
  let R := windowError D η c a b
  let K := 2*v*(4*clockMass D.N D.β D.ρ)
  let Δ := (b:ℝ)-a
  let X := K*Δ
  have hv' : 0 ≤ 2*v := by positivity
  have hK : 0 ≤ K := mul_nonneg hv' (mul_nonneg (by norm_num) (clockMass_nonneg D))
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hab
  have hX : 0 ≤ X := mul_nonneg hK hΔ
  have hV : Measurable V := (energyRate_meas D).const_mul (2*v)
  have hVc (ω : Path.Point D) : Continuous (fun z => V (ω,z)) := continuous_const.mul (energyRate_cont D ω)
  have hVb (ω : Path.Point D) (z : ℝ) : V (ω,z) ∈ Icc (0:ℝ) K :=
    ⟨mul_nonneg hv' (energyRate_bounds D z ω).1,mul_le_mul_of_nonneg_left (energyRate_bounds D z ω).2 hv'⟩
  have hR : ∀ ω : Path.Point D, R ω ∈ Icc (0:ℝ) (windowErrorBound D c a b) := windowError_bounds D η hc a b hab
  have hRm : Measurable R := windowError_meas D hN hρ η c a b hab
  have hJ (ω : Path.Point D) (z : ℝ) : J ω z = 2*v*energyIntegral D a z ω :=
    intervalIntegral.integral_const_mul (2*v) (fun x => energyRate D x ω)
  have hJm (z : ℝ) : Measurable (fun ω => J ω z) := by
    simp_rw [hJ]
    exact (energyIntegral_meas D a z).const_mul _
  have hJb (ω : Path.Point D) {z : ℝ} (hz : z ∈ Icc (a:ℝ) (b:ℝ)) : J ω z ∈ Icc (0:ℝ) X := by
    rw [hJ]
    have he := energyIntegral_bounds D hz.1 ω
    refine ⟨mul_nonneg hv' he.1,?_⟩
    refine (mul_le_mul_of_nonneg_left he.2 hv').trans ?_
    unfold X K Δ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 _) hK
  have hs (z : ℝ) (hz : z ∈ Ioc (a:ℝ) (b:ℝ)) :
      (∫ ω, Prefix.charge n (J ω) (fun u => V (ω,u)) b (R ω) z ∂Q) ≤ 0 := by
    let q : Level := ⟨z, a.2.1.trans hz.1.le,hz.2.trans b.2.2⟩
    have haq : a ≤ q := hz.1.le
    have hqb : q ≤ b := hz.2
    let H := fun ω : Path.Point D => ((n:ℝ)+1)*(J ω z)^n*V (ω,z)
    let C := ((n:ℝ)+1)*X^n*K
    have hC : 0 ≤ C := by unfold C; positivity
    have hHb (ω : Path.Point D) : H ω ∈ Icc (0:ℝ) C := by
      have h₁ := hJb ω (Ioc_subset_Icc_self hz)
      have h₂ := hVb ω z
      have h3 := pow_le_pow_left₀ h₁.1 h₁.2 n
      exact ⟨mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h₁.1 n)) h₂.1,
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h₂.2 h₂.1 (by positivity)⟩
    have hHm : Measurable H := by
      let T : Path.Point D → Path.Point D × ℝ := fun ω => (ω,z)
      have hT : Measurable T := measurable_id.prodMk measurable_const
      have hV₀ : Measurable (V ∘ T) := hV.comp hT
      exact (((hJm z).pow_const n).const_mul ((n:ℝ)+1)).mul hV₀
    have hHp (σ : Configuration D.N) :
        Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => H (ω,σ)) := by
      have hJ₀ : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => J (ω,σ) z) := by
        simp_rw [hJ]
        exact (energyIntegral_prefix D a q haq σ).const_mul _
      have hV₀ : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => V ((ω,σ),z)) :=
        (energyRate_prefix D z q σ le_rfl).const_mul _
      exact ((hJ₀.pow_const n).const_mul ((n:ℝ)+1)).mul hV₀
    have hHn (ω : Path.Point D) : ‖H ω‖ ≤ C := (Real.norm_of_nonneg (hHb ω).1).trans_le (hHb ω).2
    let A := driftIncrement D q b
    let B := fun ω => scoreStar D b ω-scoreStar D q ω
    have hA : Measurable A := driftIncrement_meas D q b hqb
    have hB : Measurable B := (measurable_scoreStar D hN hρ b).sub (measurable_scoreStar D hN hρ q)
    have hiA : Integrable (fun ω => H ω*A ω) Q := integrable_bounded_product hHm hA hC hHn
      (driftIncrement_bound D q b hqb)
    have hiB : Integrable (fun ω => H ω*B ω) Q := integrable_bounded_product hHm hB hC hHn (C:=6)
      (fun ω => (abs_sub _ _).trans ((add_le_add (scoreStar_abs_le_three D b ω) (scoreStar_abs_le_three D q ω)).trans_eq (by norm_num)))
    have hWeak : (∫ ω,H ω*B ω ∂Q) = ∫ ω,H ω*A ω ∂Q :=
      physical_weakScore D hρ q b hqb H C hHn hHp
    let L := fun ω : Path.Point D => J ω b-J ω z-R ω
    have hL : Measurable L := ((hJm b).sub (hJm z)).sub hRm
    have hLb (ω : Path.Point D) : ‖L ω‖ ≤ 2*X+windowErrorBound D c a b := by
      have hb₀ := hJb ω (show (b:ℝ) ∈ Icc (a:ℝ) (b:ℝ) from ⟨hab,le_rfl⟩)
      have hz₀ := hJb ω (Ioc_subset_Icc_self hz)
      change ‖J ω b-J ω z-R ω‖ ≤ _
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      rw [Real.norm_of_nonneg hb₀.1,Real.norm_of_nonneg hz₀.1,Real.norm_of_nonneg (hR ω).1]
      linarith only [hb₀.2,hz₀.2,(hR ω).2]
    have hiL : Integrable (fun ω => H ω*L ω) Q := integrable_bounded_product hHm hL hC hHn hLb
    have hdom (ω : Path.Point D) : H ω*L ω ≤ H ω*A ω-H ω*B ω := by
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hHb ω).1
      change J ω b-J ω z-R ω ≤ A ω-B ω
      rw [hJ,hJ]
      have he := windowDrift_lower D hη hc a q b haq hqb hCDF ω
      change 2*v*(energyIntegral D a b ω-energyIntegral D a z ω)-R ω ≤ A ω-B ω at he
      linarith only [he]
    have hh := integral_mono hiL (hiA.sub hiB) hdom
    have hiA' : Integrable (fun ω => H ω*A ω) Q := hiA
    have hiB' : Integrable (fun ω => H ω*B ω) Q := hiB
    change (∫ ω,H ω*L ω ∂Q) ≤ ∫ ω,H ω*A ω-H ω*B ω ∂Q at hh
    rw [integral_sub hiA' hiB',hWeak,sub_self] at hh
    exact hh
  have hn := prefixMoment_bounded (P:=Q) n (show (a:ℝ)≤b from hab) V R hV hVc hK (fun ω z _ => hVb ω z) hRm hR hs
  change lpNorm (fun ω => J ω b) ((n+2:ℕ):ENNReal) Q ≤ _ at hn
  simp_rw [hJ] at hn
  change lpNorm ((2*v) • energyIntegral D a b) ((n+2:ℕ):ENNReal) Q ≤ _ at hn
  rwa [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hv'] at hn

end
end SKSharp.Energy
