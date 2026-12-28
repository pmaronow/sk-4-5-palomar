module
public import MovingEndpoint

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {T : Type*} [MeasurableSpace T] {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν]
  {χ : Measure T} [IsFiniteMeasure χ] {H : T → Point D → ℝ} {l r : T → Level}
  {Y : Level → Point D → ℝ} {Q : Level → ℝ} {C E R ε B : ℝ} {L : StieltjesFunction Level}

def total (ν : Measure Level) (L : StieltjesFunction Level) (Y : Level → Point D → ℝ)
    (a b : Level) (ω : Point D) := envelope L ν (fun x => Y x ω) a b

lemma Control.total_mem (d : Control (law D) ν Y Q) (hL : L.measure.real univ ≤ 1)
    (a b : Level) : MemLp (total ν L Y a b) ⊤ (law D) := by
  have hc (s) : MemLp (cut ν Y s) ⊤ (law D) :=
    MemLp.of_bound (d.meas s).aestronglyMeasurable 4
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (d.cut_bound s ω))
  have hv : MemLp (variationValue ν L Y) ⊤ (law D) :=
    MemLp.of_bound (d.variation_meas L).aestronglyMeasurable 4
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (d.variation_bound hL ω))
  exact ((hc (Iic a)).abs.add (hc (Iic b)).abs).add (hv.const_mul 2)

lemma three_sq (x y z : ℝ) : (|x|+|y|+2*z)^2 ≤ 8*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg (|x|+|y|-2*z),
    sq_nonneg x,sq_nonneg y]

lemma Control.total_step (d : Control (law D) ν Y Q) (hL : L.measure.real univ ≤ 1)
    (a b : Level) {F : Point D → ℝ} (hf : MemLp F ⊤ (law D)) (hf' : 0 ≤ᵐ[law D] F) :
    (∫ ω, F ω*total ν L Y a b ω^2 ∂law D) ≤ 8*(
      (∫ ω, F ω*cut ν Y (Iic a) ω^2 ∂law D) +
      (∫ ω, F ω*cut ν Y (Iic b) ω^2 ∂law D) +
      (∫ ω, F ω*variationValue ν L Y ω^2 ∂law D)) := by
  have ha := (hf.fun_mul (d.cut_mark (Iic a)).bounded).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hb := (hf.fun_mul (d.cut_mark (Iic b)).bounded).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hc := (hf.fun_mul (d.variation_mark hL).bounded).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  rw [← integral_add' ha hb,← integral_add (ha.add hb) hc,← integral_const_mul]
  refine integral_mono_of_nonneg (hf'.mono fun _ hi => mul_nonneg hi (sq_nonneg _))
    (((ha.add hb).add hc).const_mul 8) ?_
  filter_upwards [hf'] with ω hω
  have he := mul_le_mul_of_nonneg_left (three_sq (cut ν Y (Iic a) ω)
    (cut ν Y (Iic b) ω) (variationValue ν L Y ω)) hω
  exact he.trans_eq (by simp only [Pi.add_apply]; ring)

theorem Control.total_cost (d : Control (law D) ν Y Q) (h : Weight (law D) χ H C E)
    (hχ : χ.real univ ≤ 1) (hL : L.measure.real univ ≤ 1) (hR : 1 ≤ R)
    (hε : 0 < ε) (hl : Endpoint χ l R) (hr : Endpoint χ r R) :
    Majorant χ (fun z => ∫ ω, H z ω*total ν L Y (l z) (r z) ω^2 ∂law D)
      (24 * payment C E R (∫ q, Q q ∂ν) ε) := by
  have ha := d.pay h hχ hR hε hl
  have hb := d.pay h hχ hR hε hr
  have hc := h.pay_fixed hχ (d.variation_mark hL) (d.variation_energy hL) hR hε
  refine ((((ha.add hb).add hc).scale (show (0:ℝ) ≤ 8 by norm_num)).mono
    ?_).enlarge (le_of_eq (by ring))
  filter_upwards [h.bounded] with z hz
  exact d.total_step hL _ _ hz.1 hz.2

end
end SKSharp.Moving
