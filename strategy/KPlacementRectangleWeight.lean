module
public import KSitesScalarRectangle
public import PlacementGates
public import HeatCubicWindowMotion

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Moving
noncomputable section

def placementVariationClock (D : Trial) (hC : Continuous (fun q : Level => cdf D q))
    (hφc : Continuous (varianceMap D)) (hφm : Monotone (varianceMap D)) : StieltjesFunction Level where
  toFun q := ((q:ℝ)+cdf D q+(varianceMap D q:ℝ))/3
  mono' x y hxy := div_le_div_of_nonneg_right
    (add_le_add (add_le_add hxy (parisiCDF_monotone D.profile.val hxy)) (hφm hxy)) (by norm_num)
  right_continuous' q := ((((continuous_subtype_val.add hC).add
    (continuous_subtype_val.comp hφc)).div_const 3).continuousAt).continuousWithinAt

theorem placementVariationClock_at (D : Trial) (hC : Continuous (fun q : Level => cdf D q))
    (hφc : Continuous (varianceMap D)) (hφm : Monotone (varianceMap D)) (q : Level) :
    placementVariationClock D hC hφc hφm q=((q:ℝ)+cdf D q+(varianceMap D q:ℝ))/3 := rfl

theorem varianceMap_le_placementVariationClock (D : Trial) (hC : Continuous (fun q : Level => cdf D q))
    (hφc : Continuous (varianceMap D)) (hφm : Monotone (varianceMap D)) {x y : Level} (hxy : x≤y) :
    |(varianceMap D y:ℝ)-varianceMap D x| ≤ 3*(placementVariationClock D hC hφc hφm y-
      placementVariationClock D hC hφc hφm x) := by
  have hm : (varianceMap D x:ℝ)≤varianceMap D y := hφm hxy
  have hc : cdf D (x:ℝ) ≤ cdf D (y:ℝ) := parisiCDF_monotone D.profile.val hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  simp only [placementVariationClock_at]
  linarith only [show (x:ℝ)≤y from hxy,hc]

theorem cdfChange (D : Trial) (hC : Continuous (fun q : Level => cdf D q))
    (hφc : Continuous (varianceMap D)) (hφm : Monotone (varianceMap D)) (k : ℝ) :
    Change (placementVariationClock D hC hφc hφm) (3*|k|) (fun q => k*cdf D q) := by
  refine ⟨mul_nonneg (by norm_num) (abs_nonneg _),fun x => ?_,fun x y hxy => ?_⟩
  · have h0 : 0≤cdf D (x:ℝ) := parisiCDF_nonneg D.profile.val x
    rw [abs_mul,abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) (parisiCDF_le_one D.profile.val x)).trans
      (by linarith only [abs_nonneg k])
  · have hc : cdf D x≤cdf D y := parisiCDF_monotone D.profile.val hxy
    have hb : cdf D y-cdf D x ≤ 3*(placementVariationClock D hC hφc hφm y-
        placementVariationClock D hC hφc hφm x) := by
      simp only [placementVariationClock_at]
      linarith only [show (x:ℝ)≤y from hxy,show (varianceMap D x:ℝ)≤varianceMap D y from hφm hxy]
    rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hc)]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg k)).trans_eq (by ring)

theorem Rectangle.list_prod {I : Type*} {L R : StieltjesFunction Level}
    (s : List I) (f : I → Level → Level → ℝ) (C : I → ℝ)
    (h : ∀ i∈s,Rectangle L R (C i) (f i)) :
    Rectangle L R ((4:ℝ)^s.length*(s.map C).prod) (fun x y => (s.map (fun i => f i x y)).prod) := by
  induction s with
  | nil => simpa only [List.length_nil,List.map_nil,List.prod_nil,pow_zero,one_mul,abs_one] using Rectangle.const L R 1
  | cons i s ih =>
    have hT := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hh := (h i (List.mem_cons_self ..)).mul hT
    simpa only [List.length_cons,List.map_cons,List.prod_cons,pow_succ',
      show 4*C i*(4^s.length*(s.map C).prod)=(4*(4:ℝ)^s.length)*(C i*(s.map C).prod) by ring] using hh

end
end SKSharp.Moving

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Moving SKSharp.Scalar

def Draw.coefficientCap : Draw → ℝ
  | .join _ k => max 1 (3*|(1:ℝ)-k|)
  | _ => 1

theorem trialFree_atomless (D : Trial) (hφ : StrictMono (varianceMap D)) (mass : VarianceClockMassTransport D)
    (q : ClockLevel) : freeMeasure D {q}=0 := by
  have h := mass.2.2.2.2.2.1 (varianceMap D q)
  have he : (varianceMap D) ⁻¹' {varianceMap D q}={q} := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,hφ.injective.eq_iff]
  rw [imageFreeMeasure,Measure.map_apply hφ.monotone.measurable (measurableSet_singleton _),he] at h
  exact h

theorem trialJoin_eq (D : Trial) (hφ : StrictMono (varianceMap D)) (mass : VarianceClockMassTransport D)
    (q : ClockLevel) (k : ℕ) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    w.left q-(k:ℝ)*w.right q=(1-(k:ℝ))*cdf D q := by
  intro w
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hr : w.right q=cdf D q :=
    (nativeScalarWeights_right_eq_ofFree D.profile.val D.s hs D.profile.property q).symm
  have hL : w.left=w.right := CompactWeights.ofFree_cdf_eq D.s (freeMeasure D) (trialFree_atomless D hφ mass)
  rw [hL,hr]
  ring

theorem Draw.coeff_rectangle (D : Trial) (hφc : Continuous (varianceMap D))
    (hφ : StrictMono (varianceMap D)) (mass : VarianceClockMassTransport D)
    (σ : Times) (u v : ClockLevel) (l r c d : Level) (P : Draw) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let L := placementVariationClock D mass.2.2.2.1 hφc hφ.monotone
    Rectangle L L P.coefficientCap (fun x y =>
      P.coeff w (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y))) := by
  intro w L
  cases P with
  | stay => simpa only [Draw.coeff,Draw.coefficientCap,abs_one] using Rectangle.const L L 1
  | birth v a b => simpa only [Draw.coeff,Draw.coefficientCap,abs_neg,abs_one] using Rectangle.const L L (-1)
  | join p k =>
    let f (q : Level) := (1-(k:ℝ))*cdf D q
    have hf : Change L (3*|(1:ℝ)-k|) f := cdfChange D mass.2.2.2.1 hφc hφ.monotone (1-(k:ℝ))
    have he (x y : Level) : (Draw.join p k).coeff w
          (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y)) =
        f (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y) p) :=
      trialJoin_eq D hφ mass _ k
    simp only [he,Draw.coefficientCap]
    by_cases hpv : p=v
    · subst p
      simpa only [Function.update_self] using
        (Rectangle.rightOnly (L := L) (hf.clamp c d)).mono_bound (le_max_right 1 (3*|(1:ℝ)-k|))
    · rw [show (fun x y => f (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y) p)) =
          (fun x _ : Level => f (Function.update σ u (clampLevel l r x) p)) by
          funext x y; rw [Function.update_of_ne hpv]]
      by_cases hpu : p=u
      · subst p
        simpa only [Function.update_self] using
          (Rectangle.leftOnly (R := L) (hf.clamp l r)).mono_bound (le_max_right 1 (3*|(1:ℝ)-k|))
      · simpa only [Function.update_of_ne hpu] using
          (Rectangle.const L L (f (σ p))).mono_bound ((hf.size (σ p)).trans (le_max_right 1 (3*|(1:ℝ)-k|)))

theorem draws_coeff_rectangle (D : Trial) (hφc : Continuous (varianceMap D))
    (hφ : StrictMono (varianceMap D)) (mass : VarianceClockMassTransport D)
    (σ : Times) (u v : ClockLevel) (l r c d : Level) (draws : List Draw) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let L := placementVariationClock D mass.2.2.2.1 hφc hφ.monotone
    Rectangle L L ((4:ℝ)^draws.length*(draws.map Draw.coefficientCap).prod) (fun x y =>
      (draws.map (fun P =>
        P.coeff w (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y)))).prod) := by
  intro w L
  exact Rectangle.list_prod draws _ Draw.coefficientCap (fun P _ => P.coeff_rectangle D hφc hφ mass σ u v l r c d)

end
end SKSharp.Heat.Placement
