module
public import LowerDensity
public import Profiles

@[expose] public section

open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper FRSB
open scoped NNReal

namespace SKSharp.LowerDensity
noncomputable section

theorem uniform_secants {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ k K : ℝ, 0 < k ∧ k ≤ 1 ∧ 0 < K ∧
      ∀ x ∈ Icc 0 J.q, ∀ y ∈ Icc 0 J.q, x ≤ y →
        k*(y-x) ≤ smoothPart β y - smoothPart β x ∧
          smoothPart β y - smoothPart β x ≤ K*(y-x) := by
  have hb := zero_lt_one.trans hβ
  obtain ⟨k,hk,hlo⟩ := uniform_lower hβ J
  have hc : ContinuousOn (density β J.q) (Icc 0 J.q) :=
    (parisiSmoothDensity_regular_of_support_interval β hb.ne' _
      (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support).1.continuousOn
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hK0 : 0 < K := hk.trans_le ((hlo 0 ⟨le_rfl,J.top.1.le⟩).trans
    (hK (mem_image_of_mem _ ⟨le_rfl,J.top.1.le⟩)))
  refine ⟨min k 1,K,lt_min hk zero_lt_one,min_le_right _ _,hK0,?_⟩
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨z,hz,e⟩ := secantDensity hb J.top J.support hx.1 hy.2 hlt
  have hz' : z ∈ Icc 0 J.q := ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hlo z hz')) (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hz')) (sub_nonneg.mpr hxy)⟩

theorem signed_bounds {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      ∀ {n : ℕ} {l : Fin n → ℝ} {D : Trial} {B M L δ R : ℝ}, Design D J l B M L δ R →
        ∀ (v : Fin n → Bool) {p : Profile D.s}, Formula p (J.spreadCDF D.s R) l L δ v →
          (∀ x ∈ Icc (0:ℝ) 1, (k/2)*x ≤ Paper.parisiCDF p.val x) ∧
          ∀ x ∈ Icc (D.s/k) (J.q-R), ∀ y ∈ Icc (D.s/k) (J.q-R), x ≤ y →
            (k/2)*(y-x) ≤ Paper.parisiCDF p.val y - Paper.parisiCDF p.val x ∧
              Paper.parisiCDF p.val y - Paper.parisiCDF p.val x ≤ K*(y-x) := by
  obtain ⟨k,K,hk,hk1,hK,hs⟩ := uniform_secants hβ J
  refine ⟨k,2*K,hk,by positivity,fun {n l D B M L δ R} d v p hp => ?_⟩
  have hzero : smoothPart β 0 = 0 := momentQuotient_initial_zero _ _
  have hregular (x : ℝ) (hx : x ∈ Icc 0 J.q) : k*x ≤ J.regular x := by
    rw [Core.regular,projIcc_of_mem _ hx]
    simpa only [sub_zero,hzero] using (hs 0 ⟨le_rfl,J.top.1.le⟩ x hx hx.1).1
  have hbase (x : ℝ) (hx : x ∈ Icc 0 J.q) : k*x ≤ J.spreadCDF D.s R x := by
    have hstep : 0 ≤ stepCDF J.q R x :=
      (show 0 = ramp 0 by norm_num [ramp]).trans_le (rampMono (le_max_left _ _))
    exact (hregular x hx).trans ((le_add_of_nonneg_right (mul_nonneg (J.nonnegative d.hot) hstep)).trans
      (le_max_right _ _))
  have h0 : Paper.parisiCDF p.val 0 = J.spreadCDF D.s R 0 := by
    rw [hp _ ⟨le_rfl,zero_le_one⟩, d.tiling.off v (fun h => J.start.not_gt h.1),add_zero]
  constructor
  · intro x hx
    rcases le_total x J.q with hxq|hqx
    · have he := (d.increments v hp 0 ⟨le_rfl,zero_le_one⟩ x hx hx.1).1
      have hb := hbase x ⟨hx.1,hxq⟩
      rw [h0] at he
      have hf0 : 0 ≤ J.spreadCDF D.s R 0 := D.floorRange.1.le.trans (le_max_left _ _)
      nlinarith only [he,hb,hf0,mul_nonneg hk.le hx.1]
    · rw [hp _ hx,J.spreadAt (floorBound D).2 d.spread hqx,
        d.tiling.off v (fun hx' => (J.interior.trans_le hqx).not_gt hx'.2),add_zero]
      exact (mul_le_mul_of_nonneg_right (show k/2 ≤ 1 by linarith) hx.1).trans
        ((one_mul x).le.trans hx.2)
  intro x hx y hy hxy
  have ha : 0 ≤ D.s/k := div_nonneg D.floorRange.1.le hk.le
  have hsub : Icc (D.s/k) (J.q-R) ⊆ Ico (0:ℝ) J.q :=
    fun z hz => ⟨ha.trans hz.1, hz.2.trans_lt (sub_lt_self _ d.spread)⟩
  have hu : Icc (D.s/k) (J.q-R) ⊆ Icc (0:ℝ) 1 :=
    hsub.trans (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl J.top.2.le))
  have hspread (z : ℝ) (hz : z ∈ Icc (D.s/k) (J.q-R)) :
      J.spreadCDF D.s R z = smoothPart β z := by
    have hz' := hsub hz
    have hfloor : D.s ≤ equilibrium β z := by
      rw [J.left d.hot hz']
      have hz₀ : D.s ≤ k*z := by
        simpa only [mul_comm] using (div_le_iff₀ hk).mp hz.1
      exact hz₀.trans (by simpa only [hzero,sub_zero] using
        (hs 0 ⟨le_rfl,J.top.1.le⟩ z (Ico_subset_Icc_self hz') hz'.1).1)
    rw [J.spreadBefore d.hot _ d.spread hz'.1 hz.2,initial,max_eq_right hfloor,J.left d.hot hz']
  obtain ⟨hl,hh⟩ := d.increments v hp x (hu hx) y (hu hy) hxy
  rw [hspread _ hx,hspread _ hy] at hl hh
  obtain ⟨hl',hh'⟩ := hs x (Ico_subset_Icc_self (hsub hx)) y (Ico_subset_Icc_self (hsub hy)) hxy
  constructor
  · nlinarith only [hl,hl',mul_nonneg hk.le (sub_nonneg.mpr hxy)]
  · nlinarith only [hh,hh',mul_nonneg hK.le (sub_nonneg.mpr hxy)]

theorem freeReal_sandwich (D : Trial) {a b k K : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hc : ContinuousOn (Paper.parisiCDF D.profile.val) (Icc a b))
    (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      k*(y-x) ≤ Paper.parisiCDF D.profile.val y - Paper.parisiCDF D.profile.val x ∧
        Paper.parisiCDF D.profile.val y - Paper.parisiCDF D.profile.val x ≤ K*(y-x)) :
    let ν := ((freeMeasure D).map (Subtype.val : Level → ℝ)).restrict (Ioc a b)
    ENNReal.ofReal k • volume.restrict (Ioc a b) ≤ ν ∧ ν ≤
      ENNReal.ofReal K • volume.restrict (Ioc a b) := by
  let U := Ioc a b
  let p := projIcc a b hab
  let A := Paper.parisiCDF D.profile.val
  let μ := (D.profile.val : Measure Level).map Subtype.val
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hA : Continuous (fun x => A (p x)) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  let g : StieltjesFunction ℝ := {
    toFun := fun x => A (p x)
    mono' := (Paper.parisiCDF_monotone _).comp (monotone_projIcc _)
    right_continuous' := fun x => hA.continuousWithinAt
  }
  let g₁ : StieltjesFunction ℝ := {
    toFun := fun x => A (p x) - k*(p x : ℝ)
    mono' := by
      intro x y hxy
      have h := (hl _ (p x).property _ (p y).property (monotone_projIcc hab hxy)).1
      unfold A
      linarith
    right_continuous' := fun x => (hA.sub (continuous_const.mul
      (continuous_subtype_val.comp continuous_projIcc))).continuousWithinAt
  }
  let g₂ : StieltjesFunction ℝ := {
    toFun := fun x => K*(p x : ℝ) - A (p x)
    mono' := by
      intro x y hxy
      have h := (hl _ (p x).property _ (p y).property (monotone_projIcc hab hxy)).2
      unfold A
      linarith
    right_continuous' := fun x => ((continuous_const.mul
      (continuous_subtype_val.comp continuous_projIcc)).sub hA).continuousWithinAt
  }
  let k' : ℝ≥0 := ⟨k,hk⟩
  let K' : ℝ≥0 := ⟨K,hK⟩
  have hg : μ.restrict U = g.measure.restrict U := by
    rw [← measure_cdf (μ := μ)]
    apply stieltjes_restrict_Ioc_congr (cdf μ) g a b
    intro x hx
    change cdf μ x = A (p x)
    have hp : p x = ⟨x,hx⟩ := projIcc_of_mem hab hx
    rw [← parisiCDF_eq_realCDF,hp]
  have hg₁ : g.measure.restrict U =
      ENNReal.ofReal k • volume.restrict U + g₁.measure.restrict U := by
    have he := stieltjes_restrict_Ioc_congr g (k' • StieltjesFunction.id + g₁) a b
      (by intro x hx
          change A (p x) = k*x + (A (p x) - k*(p x : ℝ))
          have hh : (p x:ℝ) = x := congrArg Subtype.val (projIcc_of_mem _ hx)
          rw [hh]
          ring)
    rw [StieltjesFunction.measure_add,StieltjesFunction.measure_smul,← Real.volume_eq_stieltjes_id,
      Measure.restrict_add,Measure.restrict_smul] at he
    exact he.trans (by
      change (k':ENNReal) • volume.restrict U + g₁.measure.restrict U = _
      rw [show (k':ENNReal) = ENNReal.ofReal k from ENNReal.ofReal_coe_nnreal.symm])
  have hg₂ : g.measure.restrict U + g₂.measure.restrict U = ENNReal.ofReal K • volume.restrict U := by
    have he := stieltjes_restrict_Ioc_congr (g+g₂) (K' • StieltjesFunction.id) a b
      (by intro x hx
          change A (p x) + (K*(p x : ℝ)-A (p x)) = K*x
          have hh : (p x:ℝ) = x := congrArg Subtype.val (projIcc_of_mem _ hx)
          rw [hh]
          ring)
    rw [StieltjesFunction.measure_add,StieltjesFunction.measure_smul,← Real.volume_eq_stieltjes_id,
      Measure.restrict_add,Measure.restrict_smul] at he
    exact he.trans (by
      change (K':ENNReal) • volume.restrict U = _
      rw [show (K':ENNReal) = ENNReal.ofReal K from ENNReal.ofReal_coe_nnreal.symm])
  have hf : μ.restrict U = ((freeMeasure D).map (Subtype.val : Level → ℝ)).restrict U := by
    unfold μ
    rw [← root_add_parisiFreeMeasure _ _ (floorBound D) D.profile.property,
      Measure.map_add _ _ measurable_subtype_coe,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,Measure.map_dirac zeroOverlap]
    change (ENNReal.ofReal D.s • Measure.dirac (0:ℝ) + ((freeMeasure D).map Subtype.val)).restrict U = _
    rw [Measure.restrict_add,Measure.restrict_smul,restrict_dirac' measurableSet_Ioc,
      ite_eq_right (show (0:ℝ) ∉ U from fun h => not_lt_of_ge ha.le h.1),smul_zero,zero_add]
  change ENNReal.ofReal k • volume.restrict U ≤ _ ∧ _ ≤ ENNReal.ofReal K • volume.restrict U
  rw [← hf,hg]
  exact ⟨(Measure.le_add_right le_rfl).trans_eq hg₁.symm,
    (Measure.le_add_right le_rfl).trans_eq hg₂⟩

end
end SKSharp.LowerDensity
