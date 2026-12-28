module
public import ImageClock
public import Transport

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup
namespace SKSharp
noncomputable section

variable {l L r : ℝ}

def window (l L : ℝ) : Measure Level :=
  ENNReal.ofReal L⁻¹ • (volume.restrict (Ioc (l-L) (l+2*L))).map (projIcc 0 1 zero_le_one)

instance (l L : ℝ) : IsFiniteMeasure (window l L) := by
  constructor
  unfold window
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem windowScale (l : ℝ) (hL : 0 < L) :
    ENNReal.ofReal L • window l L =
      (volume.restrict (Ioc (l-L) (l+2*L))).map (projIcc 0 1 zero_le_one) := by
  rw [window,smul_smul,← ENNReal.ofReal_mul hL.le,mul_inv_cancel₀ hL.ne',
    ENNReal.ofReal_one,one_smul]

theorem windowMass (l : ℝ) (hL : 0 < L) : (window l L).real univ = 3 := by
  rw [window,measureReal_def,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (inv_nonneg.mpr hL.le),ENNReal.toReal_ofReal (by linarith)]
  field_simp
  ring

theorem windowCover (l : ℝ) (hL : 0 < L) :
    (volume.restrict (Ioc l (l+L))).map (projIcc 0 1 zero_le_one) ≤
      ENNReal.ofReal L • window l L := by
  rw [windowScale l hL]
  exact Measure.map_mono (Measure.restrict_mono
    (Ioc_subset_Ioc (by linarith) (by linarith)) le_rfl) continuous_projIcc.measurable

theorem windowIntegral (l : ℝ) (hL : 0 < L) {f : Level → ℝ} (hf : Measurable f) :
    (∫ z in Ioc (l-L) (l+2*L), f (projIcc 0 1 zero_le_one z)) =
      L * ∫ z, f z ∂window l L := by
  have h := congrArg (fun m : Measure Level => ∫ z, f z ∂m) (windowScale l hL)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hL.le,smul_eq_mul,
    integral_map continuous_projIcc.measurable.aemeasurable hf.aestronglyMeasurable] at h
  exact h.symm

def windowCost (D : Trial) (l L : ℝ) := ∫ z, localMoment D z ∂window l L

theorem windowCost_nonneg (D : Trial) (l L : ℝ) : 0 ≤ windowCost D l L :=
  integral_nonneg fun z => (QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) z).1

theorem windowSum (D : Trial) (hρ : 0 < D.ρ) {n : ℕ} {K : ℝ}
    (left : Fin n → ℝ) (hK : 0 ≤ K)
    (hc : (∑ i, window (left i) L) ≤ ENNReal.ofReal K • freeMeasure D) :
    (∑ i, windowCost D (left i) L) ≤ K * defect D := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have h := integral_mono_measure (f := localMoment D) hc
    (.of_forall (fun z => (QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) z).1))
    ((localMoment_integrable D hρ _).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_finsetSum_measure (fun i _ => localMoment_integrable D hρ (window (left i) L)),
    integral_smul_measure, ENNReal.toReal_ofReal hK,smul_eq_mul] at h
  exact h

theorem bracketed {φ : ℝ → ℝ} (hm : Monotone φ) (hc : Continuous φ)
    (hr : 0 < r) (hs : r ≤ L)
    (he : (∫ z in Ioc (l-L) (l+2*L), (φ z-z)^2) < r^3/8)
    {u : ℝ} (hu : u ∈ Icc l (l+L)) :
    ∃ y ∈ Icc (l-L) (l+2*L), φ y = u ∧ |y-u| ≤ r := by
  have avoid {x : ℝ} (hx : Ioc x (x+r/2) ⊆ Ioc (l-L) (l+2*L))
      (h : ∀ z ∈ Ioc x (x+r/2), r/2 ≤ |φ z-z|) : False := by
    have hi : IntegrableOn (fun z => (φ z-z)^2) (Ioc (l-L) (l+2*L)) :=
      (show Continuous (fun z => (φ z-z)^2) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h₁ := setIntegral_mono_set hi (.of_forall (fun z => sq_nonneg _)) (.of_forall hx)
    have h₂ : (∫ _ in Ioc x (x+r/2), (r/2)^2) ≤ ∫ z in Ioc x (x+r/2), (φ z-z)^2 := by
      apply integral_mono_ae (integrable_const _) (hi.mono_set hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (h z hz) 2
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      max_eq_left (by linarith)] at h₂
    linarith only [h₂.trans_lt (h₁.trans_lt he)]
  have h₁ : φ (u-r) ≤ u := by
    by_contra! hb
    refine avoid (x := u-r) (Ioc_subset_Ioc (by linarith [hu.1]) (by linarith [hu.2])) ?_
    intro z hz
    exact (show r/2 ≤ φ z-z by linarith [hm hz.1.le,hz.2]).trans (le_abs_self _)
  have h₂ : u ≤ φ (u+r) := by
    by_contra! hb
    refine avoid (x := u+r/2) (Ioc_subset_Ioc (by linarith [hu.1]) (by linarith [hu.2])) ?_
    intro z hz
    have hz' : z ≤ u+r := by linarith [hz.2]
    exact (show r/2 ≤ -(φ z-z) by linarith [hm hz',hz.1]).trans (neg_le_abs _)
  obtain ⟨y,hy,hyu⟩ := intermediate_value_Icc (by linarith : u-r ≤ u+r) hc.continuousOn
    (show u ∈ Icc _ _ from ⟨h₁,h₂⟩)
  exact ⟨y, ⟨by linarith [hy.1,hu.1],by linarith [hy.2,hu.2]⟩,hyu,
    abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩

variable (O : Trial) (p m : Profile O.s)

theorem errorOnWindow (hρ : 0 < O.ρ) (hL : 0 < L)
    (hi : Icc (l-L) (l+2*L) ⊆ Icc (0:ℝ) 1) :
    (∫ z in Ioc (l-L) (l+2*L), (clock O p z - z)^2) ≤
      L * windowCost (atProfile O p) l L := by
  let D := atProfile O p
  let π := projIcc (0:ℝ) 1 zero_le_one
  have hc : Continuous (fun z => (clock O p z-z)^2) := by
    have := clockCont O p
    fun_prop
  have hf : Measurable (localMoment D) :=
    QuantitativePaper.measurable_vectorConditionalReplicaDefect D.positiveSize D.profile.val D.β
      (oldTime D) D.s D.positiveBeta.ne' (by unfold oldTime; change 1-O.ρ < 1; linarith)
  have hI : IntegrableOn (fun z => localMoment D (π z)) (Ioc (l-L) (l+2*L)) := by
    apply (integrable_const (4:ℝ)).mono' (hf.comp continuous_projIcc.measurable).aestronglyMeasurable
    filter_upwards with z
    obtain ⟨ha,hb⟩ := QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) (π z)
    change ‖localMoment D (π z)‖ ≤ 4
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ localMoment D (π z) from ha)]
    exact hb
  unfold windowCost
  rw [← windowIntegral l hL hf]
  apply integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hI
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have he := pointError O p hρ (π z)
  have ht : ((π z : Level) : ℝ) = z := congrArg Subtype.val
    (projIcc_of_mem zero_le_one (hi (Ioc_subset_Icc_self hz)))
  change (realMean O p z - (π z:ℝ))^2 ≤ _ at he
  rw [ht] at he
  change (clock O p z-z)^2 ≤ localMoment D (π z)
  rw [clock,add_sub_cancel_left,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
    (blendRange O hρ).1 (blendRange O hρ).2.le)).trans he

def crossing (l L x : ℝ) :=
  (l-L) + SKSharp.imageCDF (volume.restrict (Ioc (l-L) (l+2*L)))
    (fun z => (clock O p z-l)/L) x

theorem crossingMono (l L : ℝ) : Monotone (crossing O p l L) := by
  intro x y hxy
  exact add_le_add le_rfl (measureReal_mono (fun z hz => le_trans hz hxy))

theorem crossingSpec (hρ : 0 < O.ρ) (hr : 0 < r) (hs : r ≤ L)
    (hi : Icc (l-L) (l+2*L) ⊆ Icc (0:ℝ) 1)
    (he : L * windowCost (atProfile O p) l L < r^3/8)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let y := crossing O p l L x
    y ∈ Icc (l-L) (l+2*L) ∧ clock O p y = l+L*x ∧ |y-(l+L*x)| ≤ r := by
  have hL := hr.trans_le hs
  have h := (errorOnWindow O p hρ hL hi).trans_lt he
  have hu : l+L*x ∈ Icc l (l+L) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hL.le hx.1),
      add_le_add le_rfl (mul_le_of_le_one_right hL.le hx.2)⟩
  have hm := clockMono O p hρ
  obtain ⟨y,hy,hyu,hy'⟩ := bracketed hm.monotone (clockCont O p) hr hs h hu
  have hyx : crossing O p l L x = y := by
    have ht : {z | (clock O p z-l)/L ≤ x} = Iic y := by
      ext z
      rw [mem_ofPred,div_le_iff₀ hL,sub_le_iff_le_add,mul_comm,add_comm,← hyu,mem_Iic]
      exact hm.le_iff_le
    have hv : Iic y ∩ Ioc (l-L) (l+2*L) = Ioc (l-L) y := by
      ext z
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hy.2⟩⟩
    rw [crossing,SKSharp.imageCDF,ht,measureReal_restrict_apply measurableSet_Iic,hv,
      Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hy.1)]
    ring
  dsimp only
  rw [hyx]
  exact ⟨hy,hyu,hy'⟩

theorem crossingArea (hρ : 0 < O.ρ) (l : ℝ) (hL : 0 < L) :
    (∫ x in (0:ℝ)..1, |crossing O p l L x - crossing O m l L x|) ≤
      clockChange O p m (window l L) := by
  let ν := volume.restrict (Ioc (l-L) (l+2*L))
  let f (q : Profile O.s) := fun z => (clock O q z-l)/L
  have h (q : Profile O.s) : Continuous (f q) :=
    ((clockCont O q).sub continuous_const).div_const _
  have hi : Integrable (fun z => |f p z - f m z|) ν :=
    ((h p).sub (h m)).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc := cdfTransport ν (h p).measurable (h m).measurable hi (a := 0) (b := 1)
    (S := univ) MeasurableSet.univ (fun _ hz => (hz trivial).elim)
  rw [setIntegral_univ] at hc
  simp only [intervalIntegral.integral_of_le zero_le_one, crossing,add_sub_add_left_eq_sub]
  refine hc.trans ?_
  let g := fun z => |realMean O p z-realMean O m z|
  have hg : Integrable g ν := by
    have hu (q : Profile O.s) : Continuous (realMean O q) :=
      continuous_vectorMeanOverlapReal q.val O.β (oldTime O) O.s (oldTimeBound O)
    exact ((hu p).sub (hu m)).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ht : (∫ z, g z ∂ν) = L*clockChange O p m (window l L) := by
    have hu (q : Profile O.s) : Continuous (expectedSelfOverlap (atProfile O q)) :=
      continuous_vectorMeanOverlap q.val O.β (oldTime O) O.s (oldTimeBound O)
    exact windowIntegral l hL ((hu p).sub (hu m)).abs.measurable
  calc
    _ ≤ ∫ z, g z / L ∂ν := by
      apply integral_mono hi (hg.div_const L)
      intro z
      have e : f p z - f m z = blend O * (realMean O p z-realMean O m z) / L := by
        unfold f clock
        ring
      dsimp only
      rw [e,abs_div,abs_mul,abs_of_pos hL,abs_of_nonneg (blendRange O hρ).1]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
        (blendRange O hρ).2.le) hL.le
    _ = _ := by rw [integral_div, ht,mul_div_cancel_left₀ _ hL.ne']

end
end SKSharp
