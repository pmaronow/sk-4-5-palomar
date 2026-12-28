module
public import FRSB.CrossMomentTransfer
public import FRSB.ForwardStateLawLimit

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Paper FRSB
open scoped Topology
namespace SKSharp.LowerDensity
noncomputable section

theorem covarianceLower (P : Measure ℝ) [IsProbabilityMeasure P] (f g : ℝ → ℝ)
    (hf : Integrable f P) (hg : Integrable g P)
    (hfg : Integrable (fun x => f x*g x) P) (hs : ∀ᵐ x ∂P, x ∈ Ici (0:ℝ))
    (hfm : MonotoneOn f (Ici 0)) (hgm : MonotoneOn g (Ici 0))
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ A, ∀ y ∈ B, c ≤ f y-f x ∧ d ≤ g y-g x) :
    (c*d)*(P.real A*P.real B)/2 ≤ crossingCovariance P f g := by
  let C := A ×ˢ B
  let H (p : ℝ × ℝ) := (f p.1-f p.2)*(g p.1-g p.2)
  have hI : Integrable H (P.prod P) := integrable_crossing_difference P f g hf hg hfg
  have hC : MeasurableSet C := hA.prod hB
  have hP : ∀ᵐ p ∂P.prod P, p ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.prod measurableSet_Ici)).mpr
    filter_upwards [hs] with x hx
    filter_upwards [hs] with y hy
    exact ⟨hx,hy⟩
  have hle : (∫ p, C.indicator (fun _ => c*d) p ∂P.prod P) ≤ ∫ p, H p ∂P.prod P := by
    apply integral_mono_ae ((integrable_const _).indicator hC) hI
    filter_upwards [hP] with p hp
    by_cases h : p ∈ C
    · rw [indicator_of_mem h,show H p = (f p.2-f p.1)*(g p.2-g p.1) by unfold H; ring]
      obtain ⟨h₁,h₂⟩ := hgap p.1 h.1 p.2 h.2
      exact mul_le_mul h₁ h₂ hd (hc.trans h₁)
    · rw [indicator_of_notMem h]
      rcases le_total p.1 p.2 with hxy|hyx
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hfm hp.1 hp.2 hxy))
          (sub_nonpos.mpr (hgm hp.1 hp.2 hxy))
      · exact mul_nonneg (sub_nonneg.mpr (hfm hp.2 hp.1 hyx))
          (sub_nonneg.mpr (hgm hp.2 hp.1 hyx))
  rw [integral_indicator_const _ hC,smul_eq_mul,show (P.prod P).real C = P.real A*P.real B
    from measureReal_prod_prod A B,← crossingCovariance_independent_copies P f g hf hg hfg] at hle
  linarith only [hle]

private def cap (c x : ℝ) := max 0 (1 - 2 * |(|x| - c)|)

private theorem cap_cont (c : ℝ) : Continuous (cap c) := by unfold cap; fun_prop

private theorem cap_nonneg (c x : ℝ) : 0 ≤ cap c x := le_max_left _ _

private theorem cap_le_one (c x : ℝ) : cap c x ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg (|x| - c)])

private theorem cap_pos {c x : ℝ} (hx : x ∈ Ioo (c-1/2) (c+1/2))
    (hx' : 0 ≤ x) : 0 < cap c x := by
  have h : |x-c| < 1/2 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  unfold cap
  rw [abs_of_nonneg hx']
  exact (show 0 < 1-2*|x-c| by linarith).trans_le (le_max_right _ _)

private theorem cap_le_indicator {c x : ℝ} (hx : 0 ≤ x) :
    cap c x ≤ (Icc (c-1/2) (c+1/2)).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ Icc (c-1/2) (c+1/2)
  · rw [indicator_of_mem h]
    exact cap_le_one _ _
  rw [indicator_of_notMem h]
  have h' : 1/2 ≤ |x-c| := by
    by_contra! hlt
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hlt
    exact h ⟨by linarith,by linarith⟩
  unfold cap
  rw [abs_of_nonneg hx]
  exact max_le le_rfl (by linarith)

private theorem bridge_cap_integrable (β : ℝ) (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (c : ℝ) :
    Integrable (cap c) (crossingWeightLaw (bridgeCrossingWeight β μ s hs)) := by
  have : IsProbabilityMeasure (crossingWeightLaw (bridgeCrossingWeight β μ s hs)) :=
    crossingWeightLaw_isProbability _ (bridgeCrossingWeight_integrable β hβ μ s hs)
      (fun x _ => bridgeCrossingWeight_pos β hβ μ s hs x)
  apply Integrable.of_bound (cap_cont c).aestronglyMeasurable 1
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg (cap_nonneg _ _)]
    exact cap_le_one _ _

private theorem bridge_cap_positive (β : ℝ) (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (c : ℝ) (hc : 1/2 ≤ c) :
    0 < ∫ x, cap c x ∂crossingWeightLaw (bridgeCrossingWeight β μ s hs) := by
  let w := bridgeCrossingWeight β μ s hs
  have hac := crossingWeightLaw_base_absolutelyContinuous w
    (bridgeCrossingWeight_integrable β hβ μ s hs)
    (fun x _ => bridgeCrossingWeight_pos β hβ μ s hs x)
  have hi := bridge_cap_integrable β hβ μ s hs c
  apply (integral_pos_iff_support_of_nonneg (cap_nonneg c) hi).mpr
  have hsub : Ioo (c-1/2) (c+1/2) ⊆ Function.support (cap c) :=
    fun x hx => (cap_pos hx (by linarith [hx.1])).ne'
  refine lt_of_lt_of_le (a := 0) ?_ (measure_mono hsub)
  by_contra! hn
  have hb := hac (le_antisymm hn bot_le)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioi_self.trans
    (Ioi_subset_Ioi (by linarith))), Real.volume_Ioo] at hb
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' hb

theorem bridge_mass_lower {β a b c : ℝ} (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    (ha : 0 < a) (hb : b ≤ 1) (hc : 1/2 ≤ c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc a b,
      ∀ hs : s ∈ Ioc (0:ℝ) 1,
        κ ≤ (crossingWeightLaw (bridgeCrossingWeight β μ s hs)).real (Icc (c-1/2) (c+1/2)) := by
  let Y (s : ℝ) (ω : FRSB.BrownianSample) :=
    C β μ s ω ^ 2 * cap c (optimalStateReal β μ ω s)
  let f (s : ℝ) := ∫ ω, Y s ω ∂canonicalBrownianMeasure
  have hbnd (s : ℝ) (ω : FRSB.BrownianSample) : ‖Y s ω‖ ≤ 1 := by
    unfold Y
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (cap_nonneg _ _)]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (norm_C_le_one β μ s ω))
      (cap_le_one _ _) (cap_nonneg _ _) (by norm_num)).trans_eq (by norm_num)
  have hmeas (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Measurable (Y s) :=
    ((measurable_C β hβ μ hs).pow_const 2).mul
      ((cap_cont c).measurable.comp (measurable_optimalStateReal_time β hβ μ hs))
  have hf : ContinuousOn f (Icc a b) := by
    apply continuousOn_of_dominated (μ := canonicalBrownianMeasure) (F := Y)
      (bound := fun _ => (1:ℝ))
    · exact fun s hs => (hmeas s ⟨ha.le.trans hs.1,hs.2.trans hb⟩).aestronglyMeasurable
    · exact fun s _ => .of_forall (hbnd s)
    · exact integrable_const _
    · filter_upwards with ω
      have hC : Continuous (fun s => C β μ s ω) :=
        (continuous_parisiSpatialJet_succ β μ 1).comp (continuous_id.prodMk
          (continuous_optimalStateReal β μ ω))
      exact ((hC.pow 2).mul ((cap_cont c).comp (continuous_optimalStateReal β μ ω))).continuousOn
  have hformula (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      (∫ x, cap c x ∂crossingWeightLaw (bridgeCrossingWeight β μ s hs)) =
        f s / curvatureMoment2 β μ s :=
    integral_bridgeCrossingWeightLaw_even β hβ μ s hs _ (cap_cont c).measurable
      (fun x => by simp only [cap,abs_neg])
  have hfp (s : ℝ) (hs : s ∈ Icc a b) : 0 < f s := by
    have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨ha.trans_le hs.1,hs.2.trans hb⟩
    have hf' := bridge_cap_positive β hβ μ s hs' c hc
    rw [hformula] at hf'
    exact (div_pos_iff_of_pos_right (curvatureMoment2_pos β hβ μ ⟨hs'.1.le,hs'.2⟩)).mp hf'
  obtain ⟨κ,hκ,hmin⟩ := isCompact_Icc.exists_forall_le' hf hfp
  refine ⟨κ,hκ,fun s hs hs' => (hmin s hs).trans ?_⟩
  calc
    f s ≤ f s / curvatureMoment2 β μ s := (le_div_iff₀
      (curvatureMoment2_pos β hβ μ ⟨hs'.1.le,hs'.2⟩)).mpr
        (mul_le_of_le_one_right (hfp s hs).le (curvatureMoment2_le_one β hβ μ ⟨hs'.1.le,hs'.2⟩))
    _ = _ := (hformula s hs').symm
    _ ≤ _ := by
      let Q := crossingWeightLaw (bridgeCrossingWeight β μ s hs')
      let A := Icc (c-1/2) (c+1/2)
      have : IsProbabilityMeasure Q := crossingWeightLaw_isProbability _
        (bridgeCrossingWeight_integrable β hβ μ s hs') (fun x _ => bridgeCrossingWeight_pos β hβ μ s hs' x)
      have ho := integral_mono_ae (bridge_cap_integrable β hβ μ s hs' c)
        ((integrable_const (1:ℝ)).indicator (s := A) measurableSet_Icc)
        ((crossingWeightLaw_halfLine _).mono (fun x hx => cap_le_indicator hx))
      change (∫ x, cap c x ∂Q) ≤ (∫ x, A.indicator 1 x ∂Q) at ho
      rw [integral_indicator_one measurableSet_Icc] at ho
      exact ho

end
end SKSharp.LowerDensity
