module
public import Prefix

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 400000

def prefixIntegral {Ω : Type*} (V : Ω × ℝ → ℝ) (a : ℝ) (ω : Ω) (b : ℝ) : ℝ :=
  ∫ z in a..b, V (ω,z)

theorem measurable_prefixIntegral {Ω : Type*} [MeasurableSpace Ω] {V : Ω × ℝ → ℝ}
    (hV : Measurable V) (hc : ∀ ω, Continuous (fun z => V (ω,z))) (a : ℝ) :
    Measurable (fun p : Ω × ℝ => prefixIntegral V a p.1 p.2) := by
  let f := fun p : (Ω × ℝ) × ℝ => V (p.1.1,p.2)
  let A := {p : (Ω × ℝ) × ℝ | a < p.2 ∧ p.2 ≤ p.1.2}
  let B := {p : (Ω × ℝ) × ℝ | p.1.2 < p.2 ∧ p.2 ≤ a}
  let g := A.indicator f - B.indicator f
  have hf : Measurable f := hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have hB : MeasurableSet B := (measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have hg : Measurable g := (hf.indicator hA).sub (hf.indicator hB)
  have hEq : (fun p : Ω × ℝ => prefixIntegral V a p.1 p.2) = fun p => ∫ z, g (p,z) := by
    funext p
    have hi := (hc p.1).intervalIntegrable (μ := volume) a p.2
    unfold prefixIntegral intervalIntegral
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,
      ← integral_sub (hi.1.integrable_indicator measurableSet_Ioc)
        (hi.2.integrable_indicator measurableSet_Ioc)]
    rfl
  rw [hEq]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem prefixMoment_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) {a b : ℝ} (hab : a ≤ b) (V : Ω × ℝ → ℝ) (R : Ω → ℝ)
    (hV : Measurable V) (hc : ∀ ω, Continuous (fun z => V (ω,z)))
    {C Rmax : ℝ} (hC : 0 ≤ C)
    (hVb : ∀ ω z, z ∈ Icc a b → V (ω,z) ∈ Icc (0:ℝ) C)
    (hRm : Measurable R) (hR : ∀ ω, R ω ∈ Icc (0:ℝ) Rmax)
    (hs : ∀ z ∈ Ioc a b,
      (∫ ω, Prefix.charge n (prefixIntegral V a ω) (fun u => V (ω,u)) b (R ω) z ∂P) ≤ 0) :
    lpNorm (fun ω => prefixIntegral V a ω b) ((n+2 : ℕ) : ENNReal) P ≤
      ((n:ℝ)+2)*lpNorm R ((n+2 : ℕ) : ENNReal) P := by
  let J := prefixIntegral V a
  let B := C*(b-a)
  let K := ((n:ℝ)+1)*B^n*C
  have hB : 0 ≤ B := mul_nonneg hC (sub_nonneg.mpr hab)
  have hK : 0 ≤ K := by positivity
  have hJm := measurable_prefixIntegral hV hc a
  have hJb : Measurable (fun ω => J ω b) := hJm.comp (measurable_id.prodMk measurable_const)
  have hJ0 (z : ℝ) (hz : z ∈ Icc a b) (ω : Ω) : J ω z ∈ Icc 0 B := by
    refine ⟨intervalIntegral.integral_nonneg (μ := volume) hz.1
      (fun u hu => (hVb ω u ⟨hu.1,hu.2.trans hz.2⟩).1),?_⟩
    change (∫ u in a..z, V (ω,u)) ≤ _
    refine (intervalIntegral.integral_mono_on hz.1 ((hc ω).intervalIntegrable _ _)
      intervalIntegrable_const (fun u hu => (hVb ω u ⟨hu.1,hu.2.trans hz.2⟩).2)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 _) hC
  let w := fun (ω : Ω) (z : ℝ) => ((n:ℝ)+1)*(J ω z)^n*V (ω,z)
  have hw0 (z : ℝ) (hz : z ∈ Icc a b) (ω : Ω) : w ω z ∈ Icc (0:ℝ) K := by
    have h1 := (hJ0 z hz ω).1
    have h2 := (hVb ω z hz).1
    unfold w K
    exact ⟨by positivity,mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 (hJ0 z hz ω).2 _) (by positivity))
      (hVb ω z hz).2 h2 (by positivity)⟩
  have hEnd : ∀ᵐ ω ∂P, J ω a = 0 ∧ 0 ≤ J ω b ∧ 0 ≤ R ω :=
    .of_forall fun ω => ⟨intervalIntegral.integral_same, (hJ0 b ⟨hab, le_rfl⟩ ω).1,(hR ω).1⟩
  have hDerivative : ∀ᵐ ω ∂P,
      (∀ z ∈ uIcc a b, HasDerivAt (J ω) (V (ω,z)) z) ∧
        ContinuousOn (fun z => V (ω,z)) (uIcc a b) :=
    .of_forall fun ω => ⟨fun z _ => intervalIntegral.integral_hasDerivAt_right
      ((hc ω).intervalIntegrable _ _) (hc ω).stronglyMeasurable.stronglyMeasurableAtFilter
        (hc ω).continuousAt,(hc ω).continuousOn⟩
  let U := fun p : Ω × ℝ => Prefix.charge n (J p.1) (fun z => V (p.1,z)) b (R p.1) p.2
  have hUm : Measurable U := by
    unfold U Prefix.charge
    exact ((measurable_const.mul (hJm.pow_const n)).mul hV).mul
      (((hJb.comp measurable_fst).sub hJm).sub (hRm.comp measurable_fst))
  let ν := volume.restrict (Ioc a b)
  have hUi : Integrable U (P.prod ν) := by
    apply Integrable.of_bound hUm.aestronglyMeasurable (K*(2*B+Rmax))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hUm.norm measurable_const)).mpr
    filter_upwards with ω
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc a b))] with z hz
    have hz' : z ∈ Icc a b := Ioc_subset_Icc_self hz
    have hb' : b ∈ Icc a b := ⟨hab,le_rfl⟩
    change ‖w ω z*(J ω b-J ω z-R ω)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hw0 z hz' ω).1]
    refine mul_le_mul (hw0 z hz' ω).2 ?_ (norm_nonneg _) hK
    have htri := (norm_sub_le (J ω b-J ω z) (R ω)).trans
      (add_le_add_left (norm_sub_le _ _) _)
    rw [Real.norm_of_nonneg (hJ0 b hb' ω).1,Real.norm_of_nonneg (hJ0 z hz' ω).1,
      Real.norm_of_nonneg (hR ω).1] at htri
    linarith only [htri,(hJ0 b hb' ω).2,(hJ0 z hz' ω).2,(hR ω).2]
  have hJp : MemLp (fun ω => J ω b) ((n+2 : ℕ) : ENNReal) P :=
    MemLp.of_bound hJb.aestronglyMeasurable B (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hJ0 b ⟨hab,le_rfl⟩ ω).1]
      exact (hJ0 b ⟨hab,le_rfl⟩ ω).2)
  have hRp : MemLp R ((n+2 : ℕ) : ENNReal) P := MemLp.of_bound hRm.aestronglyMeasurable Rmax
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hR ω).1]; exact (hR ω).2)
  exact Prefix.moment n hab J (fun ω z => V (ω,z)) R hEnd hDerivative hUi hs hJp hRp

end
end SKSharp.Energy
