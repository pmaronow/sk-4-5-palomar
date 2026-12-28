module
public import Mathlib

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace SKSharp.UpperFlank
noncomputable section

variable {L Ω : Type*} [MeasurableSpace L] [MeasurableSpace Ω]

def levelSquare (P : Measure Ω) (B : L → Ω → ℝ) (q : L) : ℝ := ∫ z, B q z^2 ∂P

def pairedCovariance (P : Measure Ω) (B C : L → Ω → ℝ) (p q : L) : ℝ :=
  ∫ z, B p z*C q z ∂P

omit [MeasurableSpace L] in
theorem levelSquare_nonneg (P : Measure Ω) (B : L → Ω → ℝ) (q : L) : 0 ≤ levelSquare P B q :=
  integral_nonneg fun _ => sq_nonneg _

theorem levelSquare_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    {B : L → Ω → ℝ} (hB : Measurable (Function.uncurry B)) : Measurable (levelSquare P B) :=
  ((hB.pow_const 2).stronglyMeasurable.integral_prod_right' (ν:=P)).measurable

private theorem levelBounded_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure L) [IsFiniteMeasure μ] {B : L → Ω → ℝ} (hB : Measurable (Function.uncurry B))
    {K : ℝ} (hK : ∀ q z, |B q z| ≤ K) : Integrable (levelSquare P B) μ := by
  refine Integrable.of_bound (levelSquare_measurable P hB).aestronglyMeasurable (K^2) (.of_forall fun q => ?_)
  change ‖∫ z, B q z^2 ∂P‖ ≤ _
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun z => B q z^2) (C := K^2)
    (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK q z) 2)
  simpa only [probReal_univ,mul_one] using h

theorem pairedCovariance_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    {B C : L → Ω → ℝ} (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C)) :
    Measurable (fun z : L × L => pairedCovariance P B C z.1 z.2) := by
  let a : (L×L)×Ω → L×Ω := fun x => (x.1.1,x.2)
  let b : (L×L)×Ω → L×Ω := fun x => (x.1.2,x.2)
  have ha : Measurable a := measurable_fst.fst.prodMk measurable_snd
  have hb : Measurable b := measurable_fst.snd.prodMk measurable_snd
  have hF : Measurable (fun x : (L×L)×Ω => B x.1.1 x.2*C x.1.2 x.2) := (hB.comp ha).mul (hC.comp hb)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=P)).measurable

private theorem young_abs (x y : ℝ) : |x*y| ≤ x^2/224+56*y^2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|x|-112*|y|),sq_abs x,sq_abs y]

private theorem product_error (x y z x' y' : ℝ) :
    |x*z-x'*y'| ≤ (x^2+y^2+(x')^2)/224+
      56*((z-y)^2+(x-x')^2+(y-y')^2) := by
  have hEq : x*z-x'*y' = x*(z-y)+((x-x')*y+x'*(y-y')) := by ring
  calc
    _ ≤ |x*(z-y)|+(|(x-x')*y|+|x'*(y-y')|) := by
      rw [hEq]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := by
      have h1 := young_abs x (z-y)
      have h2 := young_abs y (x-x')
      rw [mul_comm y] at h2
      linarith only [h1,h2,young_abs x' (y-y')]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency true in
theorem paired_covariance_replacement (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Measure L) [IsFiniteMeasure η] (π : Measure (L × L)) [IsFiniteMeasure π]
    (hEarly : π.map Prod.snd ≤ η) (hLate : π.map Prod.fst ≤ (2:ℝ≥0∞) • η)
    {w : L → ℝ} {W K : ℝ} (hW : 0 ≤ W) (hK : 1 ≤ K)
    (hWeight : ∀ᵐ z ∂π, |w z.1| ≤ W) (B C Y : L → Ω → ℝ)
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C))
    (hY : Measurable (Function.uncurry Y))
    (hBd : ∀ q z, |B q z| ≤ K) (hCd : ∀ q z, |C q z| ≤ K) (hYd : ∀ q z, |Y q z| ≤ K) :
    let V := ∫ q, levelSquare P B q ∂η
    let F := (∫ q, levelSquare P (fun q ω => C q ω-B q ω) q ∂η)+
      (∫ q, levelSquare P (fun q ω => Y q ω-B q ω) q ∂η)
    |∫ z, w z.1*(pairedCovariance P B C z.1 z.2-pairedCovariance P Y Y z.1 z.2) ∂π| ≤
      7*W/224*V+225*W*F := by
  let a := levelSquare P B
  let c := levelSquare P Y
  let b := levelSquare P (fun q ω => C q ω-B q ω)
  let d := levelSquare P (fun q ω => Y q ω-B q ω)
  let V := ∫ q, a q ∂η
  let F := (∫ q, b q ∂η)+(∫ q,d q ∂η)
  let D (z : L×L) := pairedCovariance P B C z.1 z.2-pairedCovariance P Y Y z.1 z.2
  have ha : Measurable a := levelSquare_measurable P hB
  have hb : Measurable b := levelSquare_measurable P (hC.sub hB)
  have hc : Measurable c := levelSquare_measurable P hY
  have hd : Measurable d := levelSquare_measurable P (hY.sub hB)
  have hΔC : Measurable (fun z : L × Ω => C z.1 z.2-B z.1 z.2) := hC.sub hB
  have hΔY : Measurable (fun z : L × Ω => Y z.1 z.2-B z.1 z.2) := hY.sub hB
  have hi {f : L → Ω → ℝ} (hf : Measurable (Function.uncurry f)) (hf' : ∀ q z, |f q z| ≤ 2*K) :
      ∀ q, Integrable (fun z => f q z^2) P := by
    intro q
    have hq : Measurable (f q) := hf.comp (show Measurable (fun z : Ω => (q,z)) from measurable_const.prodMk measurable_id)
    exact Integrable.of_bound (hq.pow_const 2).aestronglyMeasurable ((2*K)^2)
      (.of_forall fun z => by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf' q z) 2)
  have hbK (q : L) (z : Ω) : |C q z-B q z| ≤ 2*K :=
    ((abs_sub _ _).trans (add_le_add (hCd q z) (hBd q z))).trans_eq (by ring)
  have hdK (q : L) (z : Ω) : |Y q z-B q z| ≤ 2*K :=
    ((abs_sub _ _).trans (add_le_add (hYd q z) (hBd q z))).trans_eq (by ring)
  have hiB := hi hB (fun q z => (hBd q z).trans (by linarith only [hK]))
  have hiC := hi hY (fun q z => (hYd q z).trans (by linarith only [hK]))
  have hiD := hi (f:=fun q z => Y q z-B q z) hΔY hdK
  have hiE := hi (f:=fun q z => C q z-B q z) hΔC hbK
  have hAB {G J : L → Ω → ℝ} (hG : Measurable (Function.uncurry G)) (hJ : Measurable (Function.uncurry J))
      (hG' : ∀ q z, |G q z| ≤ K) (hJ' : ∀ q z, |J q z| ≤ K) (p q : L) :
      Integrable (fun ω => G p ω*J q ω) P := by
    have hp : Measurable (G p) := hG.comp (show Measurable (fun z : Ω => (p,z)) from measurable_const.prodMk measurable_id)
    have hq : Measurable (J q) := hJ.comp (show Measurable (fun z : Ω => (q,z)) from measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (hp.mul hq).aestronglyMeasurable (K^2) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hG' p ω) (hJ' q ω) (abs_nonneg _) (zero_le_one.trans hK)
  have hD (z : L×L) : |D z| ≤ (a z.1+a z.2+c z.1)/224+56*(b z.2+d z.1+d z.2) := by
    unfold D pairedCovariance
    rw [← integral_sub (hAB hB hC hBd hCd z.1 z.2) (hAB hY hY hYd hYd z.1 z.2)]
    refine (abs_integral_le_integral_abs).trans ?_
    have hL := ((hAB hB hC hBd hCd z.1 z.2).sub (hAB hY hY hYd hYd z.1 z.2)).abs
    have hBsum : Integrable (fun ω => B z.1 ω^2+B z.2 ω^2+Y z.1 ω^2) P :=
      ((hiB z.1).add (hiB z.2)).add (hiC z.1)
    have hEsum : Integrable (fun ω => (C z.2 ω-B z.2 ω)^2+(Y z.1 ω-B z.1 ω)^2+(Y z.2 ω-B z.2 ω)^2) P :=
      ((hiE z.2).add (hiD z.1)).add (hiD z.2)
    have hP₁ := hBsum.div_const 224
    have hP₂ := hEsum.const_mul 56
    have hBpair : Integrable (fun ω => B z.1 ω^2+B z.2 ω^2) P := (hiB z.1).add (hiB z.2)
    have hEpair : Integrable (fun ω => (C z.2 ω-B z.2 ω)^2+(Y z.1 ω-B z.1 ω)^2) P :=
      (hiE z.2).add (hiD z.1)
    have hm := integral_mono hL (hP₁.add hP₂) (fun ω => by
      have h₁ : (B z.1 ω-Y z.1 ω)^2 = (Y z.1 ω-B z.1 ω)^2 := by ring
      have h₂ : (B z.2 ω-Y z.2 ω)^2 = (Y z.2 ω-B z.2 ω)^2 := by ring
      simpa only [Pi.sub_apply,Pi.add_apply,h₁,h₂] using product_error (B z.1 ω) (B z.2 ω)
        (C z.2 ω) (Y z.1 ω) (Y z.2 ω))
    exact hm.trans_eq (by
      change (∫ ω, (B z.1 ω^2+B z.2 ω^2+Y z.1 ω^2)/224+
        56*((C z.2 ω-B z.2 ω)^2+(Y z.1 ω-B z.1 ω)^2+(Y z.2 ω-B z.2 ω)^2) ∂P) = _
      rw [integral_add hP₁ hP₂,integral_div,integral_const_mul,
        integral_add hBpair (hiC z.1),integral_add (hiB z.1) (hiB z.2),
        integral_add hEpair (hiD z.2),integral_add (hiE z.2) (hiD z.1)]
      rfl)
  have haI := levelBounded_integrable P η hB hBd
  have hbI := levelBounded_integrable P η (B:=fun q z => C q z-B q z) hΔC hbK
  have hcI := levelBounded_integrable P η hY hYd
  have hdI := levelBounded_integrable P η (B:=fun q z => Y q z-B q z) hΔY hdK
  have hMarg {f : L → ℝ} (hf : Measurable f) (hf₀ : ∀ q, 0 ≤ f q) (hfI : Integrable f η) :
      Integrable (fun z : L×L => f z.1) π ∧ Integrable (fun z : L×L => f z.2) π ∧
      (∫ z, f z.1 ∂π) ≤ 2*(∫ q, f q ∂η) ∧ (∫ z, f z.2 ∂π) ≤ ∫ q, f q ∂η := by
    have hi' := hfI.smul_measure (show (2:ℝ≥0∞) ≠ ⊤ from by norm_num)
    refine ⟨(hi'.mono_measure hLate).comp_measurable measurable_fst,
      (hfI.mono_measure hEarly).comp_measurable measurable_snd,?_⟩
    constructor
    · rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
      exact (integral_mono_measure hLate (.of_forall hf₀) hi').trans_eq (by rw [integral_smul_measure]; norm_num)
    · rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
      exact integral_mono_measure hEarly (.of_forall hf₀) hfI
  obtain ⟨haL,haR,hAL,hAR⟩ := hMarg ha (levelSquare_nonneg P B) haI
  obtain ⟨_hbL,hbR,_hBL,hBR⟩ := hMarg hb (levelSquare_nonneg P _) hbI
  obtain ⟨hcL,_hcR,hCL,_hCR⟩ := hMarg hc (levelSquare_nonneg P Y) hcI
  obtain ⟨hdL,hdR,hDL,hDR⟩ := hMarg hd (levelSquare_nonneg P _) hdI
  have hCy : (∫ q,c q ∂η) ≤ 2*V+2*(∫ q,d q ∂η) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (haI.const_mul 2) (hdI.const_mul 2)]
    refine integral_mono hcI ((haI.const_mul 2).add (hdI.const_mul 2)) fun q => ?_
    unfold levelSquare
    rw [← integral_const_mul,← integral_const_mul,← integral_add ((hiB q).const_mul 2) ((hiD q).const_mul 2)]
    exact integral_mono (hiC q) (((hiB q).const_mul 2).add ((hiD q).const_mul 2))
      (fun ω => by nlinarith only [sq_nonneg (2*B q ω-Y q ω)])
  have hBsum : Integrable (fun z : L×L => a z.1+a z.2+c z.1) π := (haL.add haR).add hcL
  have hEsum : Integrable (fun z : L×L => b z.2+d z.1+d z.2) π := (hbR.add hdL).add hdR
  have hP₁ := hBsum.div_const 224
  have hP₂ := hEsum.const_mul 56
  have hBpair : Integrable (fun z : L×L => a z.1+a z.2) π := haL.add haR
  have hEpair : Integrable (fun z : L×L => b z.2+d z.1) π := hbR.add hdL
  have hMajor : Integrable (fun z : L×L => W*((a z.1+a z.2+c z.1)/224+56*(b z.2+d z.1+d z.2))) π :=
    (hP₁.add hP₂).const_mul W
  have hPoint : ∀ᵐ z ∂π, |w z.1*D z| ≤ W*((a z.1+a z.2+c z.1)/224+56*(b z.2+d z.1+d z.2)) := by
    filter_upwards [hWeight] with z hz
    rw [abs_mul]
    exact mul_le_mul hz (hD z) (abs_nonneg _) hW
  change |∫ z, w z.1*D z ∂π| ≤ 7*W/224*V+225*W*F
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hMajor hPoint).trans ?_)
  rw [integral_const_mul,integral_add hP₁ hP₂,integral_div,integral_const_mul,
    integral_add hBpair hcL,integral_add haL haR,integral_add hEpair hdR,integral_add hbR hdL]
  have hb₀ : 0 ≤ ∫ q,b q ∂η := integral_nonneg (levelSquare_nonneg P _)
  have hd₀ : 0 ≤ ∫ q,d q ∂η := integral_nonneg (levelSquare_nonneg P _)
  have hl := (mul_le_mul_of_nonneg_left hCy (by norm_num : (0:ℝ) ≤ 2))
  apply (mul_le_mul_of_nonneg_left (show _ ≤ (7/224:ℝ)*V+225*F from by
    unfold F
    linarith only [hAL,hAR,hCL,hBR,hDL,hDR,hl,hb₀,hd₀]) hW).trans_eq
  ring

end
end SKSharp.UpperFlank
