module
public import SX.Short.Statements.Local

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

private theorem shortMult_inv_le (N : ℕ) (hN : 1 ≤ N) : (1:ℝ) / N ≤ hardStart N := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hx0 : 0 ≤ (N:ℝ) ^ (-(1/5:ℝ)) := Real.rpow_nonneg hpos.le _
  have hx1 : (N:ℝ) ^ (-(1/5:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h5 : ((N:ℝ) ^ (-(1/5:ℝ))) ^ 5 = 1 / (N:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num [Real.rpow_neg_one]
  have hh : hardStart N = ((N:ℝ) ^ (-(1/5:ℝ))) ^ 2 := by
    unfold hardStart endpointWidth
    rfl
  rw [hh, ← h5]
  have h3 : ((N:ℝ) ^ (-(1/5:ℝ))) ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
  nlinarith [mul_le_mul_of_nonneg_left h3 (pow_nonneg hx0 2)]

private theorem shortMult_blend (D : Trial) (hS : 0 < scalarSpeed D) (hρ0 : 0 < D.ρ)
    (hρ1 : D.ρ < 1) (hN : (4:ℝ) ≤ D.N) (hinv : 1 / (D.N:ℝ) ≤ D.ρ) :
    0 ≤ blend D ∧ blend D ≤ 1 ∧ 0 ≤ responseFactor D ∧ responseFactor D ≤ 1 ∧
      1 - responseFactor D ≤ 3 * D.ρ ∧ blend D - responseFactor D = blend D / D.N := by
  have hNpos : (0:ℝ) < D.N := by linarith
  have hβ : 0 < D.β ^ 2 := pow_pos D.positiveBeta 2
  have hI_eq : incidentVariance D = D.β ^ 2 * (1 - D.ρ) * (((D.N:ℝ) - 1) / D.N) := by
    unfold incidentVariance oldTime
    ring
  have hS_eq : scalarSpeed D = D.β ^ 2 * D.ρ + incidentVariance D := by
    unfold scalarSpeed fieldSpeed
    rfl
  have ha1 : (3/4:ℝ) ≤ ((D.N:ℝ) - 1) / D.N := by
    rw [le_div_iff₀ hNpos]
    linarith
  have ha2 : ((D.N:ℝ) - 1) / D.N ≤ 1 := by
    rw [div_le_one hNpos]
    linarith
  have ha_inv : ((D.N:ℝ) - 1) / D.N = 1 - 1 / D.N := by
    rw [sub_div, div_self hNpos.ne']
  have hI0 : 0 ≤ incidentVariance D := by
    rw [hI_eq]
    exact mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
  have hblend : blend D = incidentVariance D / scalarSpeed D := rfl
  have hrf : responseFactor D = (((D.N:ℝ) - 1) / D.N) * blend D := by
    unfold responseFactor blend
    rw [mul_div_assoc]
  have ht0 : 0 ≤ blend D := div_nonneg hI0 hS.le
  have ht1 : blend D ≤ 1 := by
    rw [hblend, div_le_one hS, hS_eq]
    nlinarith [mul_pos hβ hρ0]
  have hm : 0 ≤ D.β ^ 2 * (1 - D.ρ) := mul_nonneg hβ.le (by linarith)
  have hIge : 3/4 * (D.β ^ 2 * (1 - D.ρ)) ≤ incidentVariance D := by
    have := mul_le_mul_of_nonneg_left ha1 hm
    rw [hI_eq]
    linarith
  have hkey : 1 - 4/3 * D.ρ ≤ blend D := by
    rw [hblend, le_div_iff₀ hS, hS_eq]
    have hρ' : 0 ≤ 4/3 * D.ρ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hIge hρ',
      mul_nonneg (sq_nonneg D.β) (mul_nonneg hρ0.le hρ0.le)]
  have hle1 : 1 - blend D ≤ 4/3 * D.ρ := by linarith
  have hrf0 : 0 ≤ responseFactor D := by
    rw [hrf]
    exact mul_nonneg (by linarith) ht0
  have hrf1 : responseFactor D ≤ 1 := by
    rw [hrf]
    have := mul_le_mul ha2 ht1 ht0 zero_le_one
    linarith
  have hrf_bound : 1 - responseFactor D ≤ 3 * D.ρ := by
    rw [hrf, ha_inv]
    have h1 : (1 / (D.N:ℝ)) * blend D ≤ 1 / D.N :=
      mul_le_of_le_one_right (by positivity) ht1
    nlinarith
  have hdiff : blend D - responseFactor D = blend D / D.N := by
    rw [hrf, ha_inv]
    ring
  exact ⟨ht0, ht1, hrf0, hrf1, hrf_bound, hdiff⟩

private theorem shortMult_point (ρ P N t r IM : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hP : 1 ≤ P)
    (hN : 0 < N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : 1 - r ≤ 3 * ρ) (hd : t - r = t / N) (hIM : |IM - 1| ≤ ρ * P) :
    |1 - r * IM| ≤ 4 * ρ * P ∧ |(1 - r * IM) - (1 - t * IM)| ≤ 2 * P / N := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hIM
  have hρP : 0 ≤ ρ * P := mul_nonneg hρ (by linarith)
  constructor
  · rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hhi hr0, mul_nonneg (sub_nonneg.mpr hr1) hρP]
    · nlinarith [mul_le_mul_of_nonneg_left hlo hr0, mul_nonneg (sub_nonneg.mpr hr1) hρP,
        mul_nonneg hρ (sub_nonneg.mpr hP)]
  · have e : (1 - r * IM) - (1 - t * IM) = (t / N) * IM := by
      rw [← hd]
      ring
    rw [e, abs_mul, abs_of_nonneg (div_nonneg ht0 hN.le)]
    have hIMa : |IM| ≤ 2 * P := by
      have hρP1 : ρ * P ≤ 1 * P := mul_le_mul_of_nonneg_right hρ1 (by linarith)
      rw [abs_le]
      constructor
      · linarith
      · linarith
    calc t / N * |IM| ≤ 1 / N * |IM| := by gcongr
      _ ≤ 1 / N * (2 * P) := mul_le_mul_of_nonneg_left hIMa (by positivity)
      _ = 2 * P / N := by ring

private theorem shortMult_cont (D : Trial) (hSp : 0 < scalarSpeed D)
    (hvc : Continuous (varianceMap D)) :
    Continuous (fun q : Level => multiplierGap D q) ∧
      Continuous (fun q : Level => oneSpinGap D q) := by
  have hK : Continuous (fun q : Level => imageMultiplier D q) := by
    have hGamma := FRSB.continuousOn_GammaPrime (Real.sqrt (scalarSpeed D))
      (Real.sqrt_pos.mpr hSp).ne' (imageProfile D)
    have hK' : ContinuousOn (imageMultiplier D) (Icc (0:ℝ) 1) :=
      hGamma.congr fun q _ =>
        HexagonPaper.scalarVarianceK_eq_GammaPrime (scalarSpeed D) hSp (imageProfile D) q
    exact continuousOn_iff_continuous_domRestrict.mp hK'
  have hKv : Continuous (fun q : Level => imageMultiplier D (varianceMap D q)) :=
    hK.comp hvc
  constructor
  · unfold multiplierGap
    exact continuous_const.sub (continuous_const.mul hKv)
  · unfold oneSpinGap
    exact continuous_const.sub (continuous_const.mul hKv)

private theorem shortMult_ae {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Z) (ζ : Measure Y) (g : Z → Y) (hg : Measurable g)
    (hle : μ.map g ≤ ζ) (P : Y → Prop) (hP : ∀ᵐ q ∂ζ, P q) :
    ∀ᵐ z ∂μ, P (g z) := by
  have h0 : ζ {q | ¬ P q} = 0 := ae_iff.mp hP
  have h1 : (μ.map g) {q | ¬ P q} = 0 := (Measure.absolutelyContinuous_of_le hle) h0
  exact ae_of_ae_map hg.aemeasurable (ae_iff.mpr h1)

public theorem ShortMultiplier : SKSharp.ShortMultiplierStatement := by
  intro _hnorm Z _ s a
  refine Filter.Eventually.of_forall fun k => ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  intro x _hk u hv f w _hw hP
  have hL : u.Local f w a := hP
  obtain ⟨-, hS, -⟩ := hL
  obtain ⟨hStg, -⟩ := hS
  obtain ⟨-, -, hSp, ⟨e, he⟩, -⟩ := f.hc
  have hvc : Continuous (varianceMap x.D) := by
    have hfun : varianceMap x.D = ⇑e := funext fun q => (he q).symm
    rw [hfun]
    exact e.continuous
  obtain ⟨hGc, hOc⟩ := shortMult_cont x.D hSp hvc
  have hND : x.D.N = n := x.time.1
  have hN4 : (4:ℝ) ≤ (x.D.N : ℝ) := by
    rw [hND]
    exact_mod_cast hn
  have hNpos : (0:ℝ) < (x.D.N : ℝ) := by linarith
  have hρ0 : 0 < x.D.ρ := f.ht.1
  have hρ1 : x.D.ρ < 1 := f.ht.2
  have hinv : 1 / (x.D.N : ℝ) ≤ x.D.ρ := by
    have hone : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
    have hsd := shortMult_inv_le x.D.N (by omega)
    have hpos : 0 < hardStart x.D.N :=
      lt_of_lt_of_le (one_div_pos.mpr hNpos) hsd
    exact hsd.trans ((one_le_div hpos).mp hone)
  obtain ⟨hb0, hb1, hr0, hr1, hr, hd⟩ := shortMult_blend x.D hSp hρ0 hρ1 hN4 hinv
  obtain ⟨bb, hcap⟩ := hv.caps
  have hcurv : ∀ᵐ q ∂u.ζ, |rightCurvature x.D (varianceMap x.D q)| ≤ x.ceiling u.j :=
    hcap.curv.mono fun q hq => hq.trans hcap.upper
  have hhgt : ∀ᵐ q ∂u.ζ,
      |imageMultiplier x.D (varianceMap x.D q) - 1| ≤ x.D.ρ * ((2:ℝ) ^ u.j) ^ 2 :=
    hcap.height
  have hboth : ∀ᵐ q ∂u.ζ,
      (|rightCurvature x.D (varianceMap x.D q)| ≤ x.ceiling u.j) ∧
      (|imageMultiplier x.D (varianceMap x.D q) - 1| ≤ x.D.ρ * ((2:ℝ) ^ u.j) ^ 2) :=
    hcurv.and hhgt
  have h2j : (1:ℝ) ≤ (2:ℝ) ^ u.j := one_le_pow₀ (by norm_num)
  have hP1 : (1:ℝ) ≤ ((2:ℝ) ^ u.j) ^ 2 := one_le_pow₀ h2j
  show u.Multiplier w
  unfold ShortRun.Multiplier
  intro b
  dsimp only
  obtain ⟨hpm, hmap⟩ := hStg b
  have hae : ∀ᵐ z ∂u.χ,
      (|rightCurvature x.D (varianceMap x.D (u.p w.length b z))| ≤ x.ceiling u.j) ∧
      (|imageMultiplier x.D (varianceMap x.D (u.p w.length b z)) - 1| ≤
        x.D.ρ * ((2:ℝ) ^ u.j) ^ 2) :=
    shortMult_ae (P := fun q : Level =>
        (|rightCurvature x.D (varianceMap x.D q)| ≤ x.ceiling u.j) ∧
        (|imageMultiplier x.D (varianceMap x.D q) - 1| ≤ x.D.ρ * ((2:ℝ) ^ u.j) ^ 2))
      u.χ u.ζ (u.p w.length b) hpm hmap hboth
  have hgM : Measurable (fun z => multiplierGap x.D (u.p w.length b z)) :=
    hGc.measurable.comp hpm
  have hoM : Measurable (fun z => oneSpinGap x.D (u.p w.length b z)) :=
    hOc.measurable.comp hpm
  refine ⟨hgM.aestronglyMeasurable, hoM.aestronglyMeasurable, ?_⟩
  filter_upwards [hae] with z hz
  obtain ⟨hz1, hz2⟩ := hz
  have hpt := shortMult_point x.D.ρ (((2:ℝ) ^ u.j) ^ 2) (x.D.N : ℝ) (blend x.D)
    (responseFactor x.D) (imageMultiplier x.D (varianceMap x.D (u.p w.length b z)))
    hρ0.le hρ1.le hP1 hNpos hb0 hb1 hr0 hr1 hr hd hz2
  exact ⟨hpt.1, hpt.2, hz1⟩

end SKSharp.Short.Proofs
