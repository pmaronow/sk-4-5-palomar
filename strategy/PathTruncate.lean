module
public import PathIntegrated

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

lemma truncate_power {u a y K T : ℝ} (hu : u ∈ Icc 0 K) (ha : a ∈ Icc (0:ℝ) 4)
    (ht : 0 < T) (p l : ℕ) :
    |u * y^p * a| ≤ K * (T^p * a + (4/T^l) * |y|^(p+l)) := by
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg hu.1,abs_of_nonneg ha.1,mul_assoc]
  refine mul_le_mul hu.2 ?_ (mul_nonneg (by positivity) ha.1) (hu.1.trans hu.2)
  rcases le_total |y| T with h|h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) ha.1).trans
      (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left ha.2 (pow_nonneg (abs_nonneg y) p)).trans ?_
  refine le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg ht.le _) ha.1) ?_
  rw [pow_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < T^l)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h l)
    (by positivity : 0 ≤ |y|^p*4)).trans_eq (by ring)

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T}
  [IsFiniteMeasure χ] {t : T → Level} {w E B U K : ℝ} {p k : ℕ} {f : Level → ℝ}

lemma absScore_fixed (χ : Measure T) [IsFiniteMeasure χ] (hm : Measurable t)
    (D : Trial) (w : ℝ) (j : ℕ) (ω : Point D) :
    Integrable (fun z => absScore D (t z) w j ω) χ := by
  have hg := (absScore_meas D w j).comp (hm.prodMk (measurable_const (a := ω)))
  refine Integrable.of_bound hg.aestronglyMeasurable ((4 / |w|)^j) (.of_forall fun z => ?_)
  change ‖absScore D (t z) w j ω‖ ≤ _
  rw [Real.norm_eq_abs,absScore,abs_pow,abs_abs,abs_div]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Y_bound D _ _) (abs_nonneg w)) _

lemma innovation_fixed (χ : Measure T) [IsFiniteMeasure χ] (hm : Measurable t)
    (D : Trial) (ω : Point D) : Integrable (fun z => innovation D (t z) ω) χ := by
  have hg := (innovation_meas D).comp (hm.prodMk (measurable_const (a := ω)))
  refine Integrable.of_bound hg.aestronglyMeasurable 4 (.of_forall fun z => ?_)
  change ‖innovation D (t z) ω‖ ≤ 4
  rw [Real.norm_of_nonneg (innovation_nonneg _ _ _)]
  exact innovation_le _ _ _

def truncation (K U E B : ℝ) (p l : ℕ) := K * (U^p * E + (4/U^l) * B^(p+l))

theorem truncate_average (hm : Measurable t) (hχ : χ.real univ ≤ 1)
    (hk : 0 < k) (hu : 0 < U) (hf : Measurable f) (hK : 0 ≤ K) (hb : ∀ q, f q ∈ Icc 0 K)
    (l : ℕ) (he : MomentBound (law D) k (collect χ t (innovation D)) E)
    (hB : 0 ≤ B)
    (hy : ∀ᵐ z ∂χ, MomentBound (law D) ((p+l)*k) (fun ω => Y D (t z) ω/w) B) :
    MomentBound (law D) k
      (fun ω => ∫ z, f (t z) * (Y D (t z) ω/w)^p * innovation D (t z) ω ∂χ)
      (truncation K U E B p l) := by
  have hh : MomentBound (law D) k (collect χ t fun q => absScore D q w (p+l)) (B^(p+l)) :=
    MomentBound.integrate hχ hk (absScore_joint D hm w (p+l)) (pow_nonneg hB _)
      (hy.mono fun _ h => h.abs.power)
  have hc := (((he.scale (U^p)).add (hh.scale (4/U^l)) hk).scale K)
  rw [abs_of_nonneg hK,abs_of_nonneg (pow_nonneg hu.le _),
    abs_of_nonneg (by positivity : 0 ≤ (4:ℝ)/U^l)] at hc
  refine hc.mono ?_ (.of_forall fun ω => ?_)
  · let g := fun z : T × Point D => f (t z.1) * (Y D (t z.1) z.2/w)^p *
      innovation D (t z.1) z.2
    have hZ : Measurable (fun z : T × Point D => (t z.1,z.2)) :=
      (hm.comp measurable_fst).prodMk measurable_snd
    have hf' : Measurable (fun z : T × Point D => f (t z.1)) := (hf.comp hm).comp measurable_fst
    have hy' : Measurable (fun z : T × Point D => Y D (t z.1) z.2) := by
      simpa only [Function.comp_def,Function.uncurry] using (Y_meas D).comp hZ
    have hi' : Measurable (fun z : T × Point D => innovation D (t z.1) z.2) := by
      simpa only [Function.comp_def,Function.uncurry] using (innovation_meas D).comp hZ
    have hg : Measurable g := (hf'.mul ((hy'.div_const w).pow_const p)).mul hi'
    exact (hg.stronglyMeasurable.integral_prod_left' (μ := χ)).aestronglyMeasurable
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (le_abs_self _))
  simp only [Pi.add_apply,collect]
  have h₁ := (innovation_fixed χ hm D ω).const_mul (U^p)
  have h₂ := (absScore_fixed χ hm D w (p+l) ω).const_mul (4/U^l)
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂,← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((h₁.add h₂).const_mul K)
    (.of_forall fun z => truncate_power (hb _) ⟨innovation_nonneg _ _ _,innovation_le _ _ _⟩ hu p l)

end
end SKSharp.Path
