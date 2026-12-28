module
public import PathDelay

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def collect {T : Type*} [MeasurableSpace T] (χ : Measure T) (t : T → Level) {D : Trial}
    (F : Level → Point D → ℝ) (ω : Point D) := ∫ z, F (t z) ω ∂χ

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T}
  [IsFiniteMeasure χ] {t : T → Level} {h L w B δ a v γ E R ε : ℝ} {n j : ℕ}

theorem collect_compare (ht : 0 < D.ρ) (hm : Measurable t)
    (hv : 0 < v) (ha : ∀ᵐ z ∂χ, v ≤ cdf D (t z)) (hγ : 0 < γ) (w : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂law D, collect χ t (fun q => oneLeaf D q w (j+1)) ω ≤
      (collect χ t (fun q => absScore D q w (j+1)) ω +
        collect χ t (fun q => partnerScore D q w (j+1)) ω)/2 +
      (j+1:ℝ)*((v*w^2*γ)⁻¹ * collect χ t (innovation D) ω +
        γ * collect χ t (fun q => oneLeaf D q w (2*j)) ω) := by
  let U := fun z : T × Point D => (t z.1,z.2)
  have hu : Measurable U := (hm.comp measurable_fst).prodMk measurable_snd
  have hx := (oneLeaf_meas D w (j+1)).comp hu
  have hy := (absScore_meas D w (j+1)).comp hu
  have hz := (partnerScore_meas D w (j+1)).comp hu
  have hh := (innovation_meas D).comp hu
  have hi := (oneLeaf_meas D w (2*j)).comp hu
  have he : ∀ᵐ z ∂χ.prod (law D), oneLeaf D (t z.1) w (j+1) z.2 ≤
      (absScore D (t z.1) w (j+1) z.2 + partnerScore D (t z.1) w (j+1) z.2)/2 +
      (j+1:ℝ)*((v*w^2*γ)⁻¹ * innovation D (t z.1) z.2 +
        γ * oneLeaf D (t z.1) w (2*j) z.2) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hx (((hy.add hz).div_const _).add
      (measurable_const.mul ((measurable_const.mul hh).add (measurable_const.mul hi)))))).mpr ?_
    exact ha.mono fun _ hq => oneLeaf_compare ht hv hq hγ w j
  have he' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [he',((oneLeaf_joint (χ := χ) D hm w (j+1)).integrable le_top).prod_left_ae,
    ((absScore_joint (χ := χ) D hm w (j+1)).integrable le_top).prod_left_ae,
    ((partnerScore_joint (χ := χ) D hm w (j+1)).integrable le_top).prod_left_ae,
    ((innovation_joint (χ := χ) D hm).integrable le_top).prod_left_ae,
    ((oneLeaf_joint (χ := χ) D hm w (2*j)).integrable le_top).prod_left_ae] with ω hω hx' hy' hz' hh' hi'
  have hc := integral_mono_ae hx' ((((hy'.add hz').div_const 2).add
    (((hh'.const_mul (v*w^2*γ)⁻¹).add (hi'.const_mul γ)).const_mul (j+1:ℝ)))) hω
  rw [integral_add' ((hy'.add hz').div_const _) (((hh'.const_mul _).add (hi'.const_mul _)).const_mul _),
    integral_div,integral_add' hy' hz',integral_const_mul,
    integral_add' (hh'.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul] at hc
  exact hc

namespace DelayData

def leafLoss (n j : ℕ) (a h L B δ v w γ E ε : ℝ) :=
  ε + penalty n j a h L B δ +
    (j+1:ℝ)*((v*w^2*γ)⁻¹ * E + γ * B^(2*j))

theorem leaf (d : DelayData D χ t h L w n j B δ) (ha : 0 < a) (hv : 0 < v)
    (hm : ∀ᵐ z ∂χ, v ≤ cdf D (t z)) (hγ : 0 < γ)
    (he : MomentBound (law D) (n+2) (collect χ t (innovation D)) E)
    (hs : Ceiling (law D) (n+2) (collect χ t fun q => absScore D q w (j+1)) R ε) :
    Ceiling (law D) (n+2) (collect χ t fun q => oneLeaf D q w (j+1))
      R (leafLoss n j a h L B δ v w γ E ε) := by
  have hp : 0 < n+2 := by omega
  have hs' := hs.perturb (d.score_gap ha) hp
  have hc := ((hs.add hs' hp).scale (show 0 ≤ (2:ℝ)⁻¹ by norm_num))
  have hr := (((Ceiling.from_zero he).scale (show 0 ≤ (v*w^2*γ)⁻¹ by positivity)).add
    ((Ceiling.from_zero d.leaf_moments).scale hγ.le) hp).scale
    (by positivity : 0 ≤ (j+1:ℝ))
  refine ((hc.add hr hp).mono ?_).weaken (le_of_eq (by ring))
    (le_of_eq (by unfold leafLoss; ring))
  filter_upwards [collect_compare d.ht d.hm hv hm hγ w j] with ω hω
  rw [div_eq_inv_mul] at hω
  exact hω

end DelayData

end
end SKSharp.Path
