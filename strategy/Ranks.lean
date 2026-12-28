module
public import Family
public import QuantitativeFollowup.StieltjesLocalCongruence

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup ProbabilityTheory FRSB
open scoped NNReal
namespace SKSharp
noncomputable section

variable {s R q a c k L B : ℝ} {O : Trial}

theorem floorBound (D : Trial) : D.s ∈ Icc (0:ℝ) 1 :=
  ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩

theorem rankMotion (D : Trial) (p m : Profile D.s) (hR : 0 ≤ R)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, Paper.parisiCDF p.val x ≤ Paper.parisiCDF m.val x)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, Paper.parisiCDF m.val x ≤ Paper.parisiCDF p.val (x+R)) :
    rankDistanceSq D.s (canonicalFreeRank (atProfile D m))
      (canonicalFreeRank (atProfile D p)) ≤ R^2 := by
  let Q := fun (v : Profile D.s) (w : ℝ) => (parisiFreeQuantile v.val D.s w : ℝ)
  have hs := floorBound D
  have : IsFiniteMeasure (freeRanks D.s) :=
    ⟨by simp [freeRanks,Real.volume_Ioo]⟩
  have h : ∀ᵐ w ∂freeRanks D.s, (Q m w-Q p w)^2 ≤ R^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have ht : D.s+w ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1,hw.1],by linarith [hw.2]⟩
    have hle (v : Profile D.s) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
        Q v w ≤ x ↔ D.s+w ≤ Paper.parisiCDF v.val x := by
      rw [← quantileLevel_eq ht]
      exact parisiQuantile_le_iff v.val _ x hx
    have hm : Q m w ≤ Q p w := (hle m _ (parisiFreeQuantile p.val D.s w).property).mpr
      ((parisiFreeQuantile_printed_cumulative p.val _ hs hw).trans
        (hl _ (parisiFreeQuantile p.val D.s w).property))
    have hp : Q p w ≤ Q m w + R := by
      rcases le_total (Q m w+R) 1 with hy|hy
      · have h0 : 0 ≤ Q m w := (parisiFreeQuantile m.val D.s w).property.1
        exact (hle p _ ⟨by positivity,hy⟩).mpr
          ((parisiFreeQuantile_printed_cumulative m.val _ hs hw).trans
            (hu _ (parisiFreeQuantile m.val D.s w).property))
      exact (parisiFreeQuantile p.val D.s w).property.2.trans hy
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const (R^2)) h).trans ?_
  rw [integral_const,freeRanks,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal (by linarith [hs.2]),smul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [hs.1])

theorem belowOne (D : Trial) (hq : q < 1) (h : Paper.parisiCDF D.profile.val q = 1) :
    (1:Level) ∉ freeSupport D := by
  have he : freeMeasure D ≤ (D.profile.val : Measure Level) := by
    rw [← root_add_parisiFreeMeasure _ _ (floorBound D) D.profile.property]
    exact Measure.le_add_left le_rfl
  let S := {z : Level | (z:ℝ) ≤ q}
  have hS : IsClosed S := isClosed_le continuous_subtype_val continuous_const
  have hh : S ∈ ae (D.profile.val : Measure Level) := by
    change (D.profile.val : Measure Level) Sᶜ = 0
    have hh : (D.profile.val : Measure Level) S = 1 := by
      simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one] using
        congrArg ENNReal.ofReal (show ((D.profile.val : Measure Level) S).toReal = 1 from h)
    rw [measure_compl hS.measurableSet (measure_ne_top _ _),measure_univ,hh,tsub_self]
  intro h1
  exact hq.not_ge (Measure.support_subset_of_isClosed hS hh (Measure.support_mono he h1))

theorem diffuse (μ : Paper.ParisiMeasure)
    (hc : ∀ x : ℝ, 0 < x → ContinuousAt (Paper.parisiCDF μ) x) :
    ∀ z : Level, z ≠ 0 → (μ : Measure Level) {z} = 0 := by
  intro z hz
  let ν := (μ : Measure Level).map Subtype.val
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have hz' : 0 < (z:ℝ) := z.property.1.lt_of_ne (fun h => hz (Subtype.ext h.symm))
  have h : ContinuousAt (cdf ν) (z:ℝ) := by
    rw [← show Paper.parisiCDF μ = ⇑(cdf ν) from funext (parisiCDF_eq_realCDF μ)]
    exact hc z hz'
  have hl := ((cdf ν).mono.continuousWithinAt_Iio_iff_leftLim_eq).mp h.continuousWithinAt
  have hu := (cdf ν).measure_singleton z
  rw [measure_cdf,hl,sub_self,ENNReal.ofReal_zero] at hu
  rw [show ν = _ from (rfl : ν = (μ : Measure Level).map Subtype.val),
    Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)] at hu
  exact measure_mono_null (show {z} ⊆ (Subtype.val : Level → ℝ) ⁻¹' {(z:ℝ)} from
    singleton_subset_iff.mpr (show (z:ℝ) = z from rfl)) hu

theorem coreMass (D : Trial) (ha : 0 < a) (hac : a ≤ c) (hk : 0 ≤ k)
    (hc : ContinuousOn (Paper.parisiCDF D.profile.val) (Icc a c))
    (hl : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y →
      k*(y-x) ≤ Paper.parisiCDF D.profile.val y - Paper.parisiCDF D.profile.val x) :
    ENNReal.ofReal k • (volume.restrict (Ioc a c)).map (projIcc 0 1 zero_le_one) ≤
      freeMeasure D := by
  let p := projIcc a c hac
  let A := Paper.parisiCDF D.profile.val
  let g : StieltjesFunction ℝ := {
    toFun := fun x => A (p x) - k*(p x : ℝ)
    mono' := by
      intro x y hxy
      have h := hl _ (p x).property _ (p y).property (monotone_projIcc hac hxy)
      unfold A
      linarith
    right_continuous' := by
      have h : Continuous (fun x => A (p x)) :=
        (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
      exact fun x => (h.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_projIcc))).continuousWithinAt
  }
  let b : ℝ≥0 := ⟨k,hk⟩
  let μ := (D.profile.val : Measure Level).map Subtype.val
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have he := stieltjes_restrict_Ioc_congr (cdf μ) (b • StieltjesFunction.id + g) a c (by
    intro x hx
    change cdf μ x = k*x + (A (p x)-k*(p x : ℝ))
    rw [show p x = ⟨x,hx⟩ from projIcc_of_mem hac hx,← parisiCDF_eq_realCDF]
    dsimp [A]
    ring)
  rw [measure_cdf,StieltjesFunction.measure_add,StieltjesFunction.measure_smul,
    ← Real.volume_eq_stieltjes_id,Measure.restrict_add,Measure.restrict_smul] at he
  have he' : ENNReal.ofReal k • volume.restrict (Ioc a c) ≤ μ.restrict (Ioc a c) := by
    rw [he]
    have hb : ENNReal.ofReal k = (b : ENNReal) := ENNReal.ofReal_coe_nnreal (p := b)
    rw [hb]
    exact Measure.le_add_right le_rfl
  have hm : μ = ENNReal.ofReal D.s • Measure.dirac (0:ℝ) +
      (freeMeasure D).map Subtype.val := by
    unfold μ
    rw [← root_add_parisiFreeMeasure _ _ (floorBound D) D.profile.property,
      Measure.map_add _ _ measurable_subtype_coe,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_dirac QuantitativePaper.zeroOverlap]
    rfl
  rw [hm,Measure.restrict_add,Measure.restrict_smul,restrict_dirac' measurableSet_Ioc,
    ite_eq_right (show (0:ℝ) ∉ Ioc a c from fun h => not_lt_of_ge ha.le h.1),
    smul_zero,zero_add] at he'
  have ht := Measure.map_mono (he'.trans Measure.restrict_le_self)
    (show Measurable (projIcc 0 1 zero_le_one) from continuous_projIcc.measurable)
  rw [Measure.map_smul _ continuous_projIcc.measurable.aemeasurable,
    Measure.map_map continuous_projIcc.measurable measurable_subtype_coe,
    show projIcc 0 1 zero_le_one ∘ (Subtype.val : Level → ℝ) = id from
      funext (projIcc_val zero_le_one),Measure.map_id] at ht
  exact ht

theorem coreWindows {n : ℕ} (D : Trial) (left : Fin n → ℝ)
    (hL : 0 < L) (hB : 0 ≤ B) (hn : 1 ≤ L * (B*n) * k)
    (hb : ∀ i, Ioc (left i-L) (left i+2*L) ⊆ Ioc a c)
    (hd : Pairwise fun i j => Disjoint (Ioc (left i-L) (left i+2*L))
      (Ioc (left j-L) (left j+2*L)))
    (hm : ENNReal.ofReal k • (volume.restrict (Ioc a c)).map (projIcc 0 1 zero_le_one) ≤
      freeMeasure D) :
    (∑ i, window (left i) L) ≤ ENNReal.ofReal (B*n) • freeMeasure D := by
  let W := fun i => Ioc (left i-L) (left i+2*L)
  let π : ℝ → Level := projIcc 0 1 zero_le_one
  have he : (∑ i, window (left i) L) =
      ENNReal.ofReal L⁻¹ • (volume.restrict (⋃ i, W i)).map π := by
    rw [Measure.restrict_iUnion (s := W) hd (fun _ => measurableSet_Ioc),
      Measure.map_sum continuous_projIcc.measurable.aemeasurable,Measure.sum_fintype,
      Finset.smul_sum]
    rfl
  have h₀ : L⁻¹ ≤ B*n*k := by
    rw [inv_le_iff_one_le_mul₀ hL]
    exact hn.trans_eq (by ring)
  rw [he]
  have hu := Measure.map_mono (Measure.restrict_mono (iUnion_subset hb) (le_refl volume))
    (show Measurable π from continuous_projIcc.measurable)
  intro S
  have hx := hm S
  rw [Measure.smul_apply,smul_eq_mul] at hx
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h₀) (hu S)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B*n),mul_assoc]
  exact mul_le_mul_right hx _

end
end SKSharp
