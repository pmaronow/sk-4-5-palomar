module
public import PathCompare
public import PathAverage

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

lemma absScore_meas (D : Trial) (w : ℝ) (j : ℕ) :
    Measurable (fun z : Level × Point D => absScore D z.1 w j z.2) :=
  ((Y_meas D).div_const w).abs.pow_const j

lemma partnerScore_meas (D : Trial) (w : ℝ) (j : ℕ) :
    Measurable (fun z : Level × Point D => partnerScore D z.1 w j z.2) := by
  refine read_joint (D := D) (t := id) measurable_id
    (F := fun a z => |otherScore D a z/w|^j) ?_
  intro σ
  let f := fun z : Level × Point D => (z.1,((z.2.1,σ) : Sample D))
  have hm : Measurable f := measurable_fst.prodMk
    (((measurable_sample D).fst.comp measurable_snd).prodMk measurable_const)
  have hc : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hs : Measurable (fun z : Level × Sample D => spinScore D z.1 z.2) :=
    measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
  have he (z : Level × Point D) : otherScore D z.1 (z.2,σ) =
      2 * spinScore D (f z).1 (f z).2 - expectedSelfOverlap D z.1 :=
    Y_eq D z.1 (z.2.1,σ)
  simp_rw [he]
  exact (((measurable_const.mul (hs.comp hm)).sub (hc.measurable.comp measurable_fst)).div_const w
    ).abs.pow_const j

lemma partnerScore_nonneg (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :
    0 ≤ partnerScore D a w j ω :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

lemma partnerScore_bound (D : Trial) (a : Level) (w : ℝ) (j : ℕ) (ω : Point D) :
    partnerScore D a w j ω ≤ (4/|w|)^j := by
  refine (integral_mono (μ := draw D a ω) Integrable.of_finite (integrable_const ((4/|w|)^j))
    (fun σ => show |otherScore D a (ω,σ)/w|^j ≤ _ from ?_)).trans_eq (by simp)
  rw [abs_div]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (otherScore_bound _ _ _) (abs_nonneg _)) j

variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {D : Trial} {t : T → Level}

lemma joint_bound {F : Level → Point D → ℝ} (hm : Measurable t)
    (hf : Measurable (Function.uncurry F)) {C : ℝ} (hb : ∀ a ω, |F a ω| ≤ C) :
    MemLp (Function.uncurry fun z => F (t z)) ⊤ (χ.prod (law D)) := by
  have h := hf.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  exact MemLp.of_bound h.aestronglyMeasurable C (.of_forall fun z =>
    (Real.norm_eq_abs _).trans_le (hb _ _))

lemma absScore_joint (D : Trial) (hm : Measurable t) (w : ℝ) (j : ℕ) :
    MemLp (Function.uncurry fun z => absScore D (t z) w j) ⊤ (χ.prod (law D)) := by
  refine joint_bound (F := fun a => absScore D a w j) hm (absScore_meas D w j)
    (C := (4/|w|)^j) (fun a ω => ?_)
  rw [absScore,abs_pow,abs_abs,abs_div]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Y_bound D a ω) (abs_nonneg _)) _

lemma partnerScore_joint (D : Trial) (hm : Measurable t) (w : ℝ) (j : ℕ) :
    MemLp (Function.uncurry fun z => partnerScore D (t z) w j) ⊤ (χ.prod (law D)) :=
  joint_bound (F := fun a => partnerScore D a w j) hm (partnerScore_meas D w j)
    (fun a ω => (abs_of_nonneg (partnerScore_nonneg D a w j ω)).trans_le
      (partnerScore_bound D a w j ω))

lemma oneLeaf_joint (D : Trial) (hm : Measurable t) (w : ℝ) (j : ℕ) :
    MemLp (Function.uncurry fun z => oneLeaf D (t z) w j) ⊤ (χ.prod (law D)) :=
  joint_bound (F := fun a => oneLeaf D a w j) hm (oneLeaf_meas D w j)
    (fun a ω => (abs_of_nonneg (oneLeaf_nonneg D a w j ω)).trans_le
      (oneLeaf_bound D a w j ω))

lemma innovation_joint (D : Trial) (hm : Measurable t) :
    MemLp (Function.uncurry fun z => innovation D (t z)) ⊤ (χ.prod (law D)) :=
  joint_bound (F := innovation D) hm (innovation_meas D)
    (fun a ω => (abs_of_nonneg (innovation_nonneg D a ω)).trans_le (innovation_le D a ω))

end
end SKSharp.Path
