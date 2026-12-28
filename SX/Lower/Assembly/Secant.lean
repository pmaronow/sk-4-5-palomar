module
public import SX.Lower.Statements.Secant

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical Topology

namespace SKSharp.Low
noncomputable section

open Sides

theorem secantWindow_of_parts (hh : SecantHessianStatement) (ht : SecantTrianglesStatement) :
    SecantWindowStatement := by
  intro β hβ
  obtain ⟨H,hH⟩ := hh β hβ
  exact ht β hβ H hH

private theorem secant_radius_pos {P : Parameters} (X : Sample P) : 0 < X.r :=
  radius_pos (by have := X.hn; omega)

private theorem secant_bill {μ : Measure ℝ} {f g : ℝ → ℝ} {K : ℝ}
    (hm : AEStronglyMeasurable f μ) (hi : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ g x) (hk : (∫ x, g x ∂μ) ≤ K) :
    Bill μ f K := by
  have hf : Integrable f μ := hi.mono' hm (by simpa only [Real.norm_eq_abs] using hb)
  exact ⟨hf,(integral_mono_ae hf.abs hi hb).trans hk⟩

private theorem secant_base {P : Parameters} (X : Sample P) :
    ∀ᵐ x ∂X.χ, x ∈ X.region :=
  ae_restrict_mem (LowerFork.retainedRegion_measurable ..)

private theorem secant_bound {a b c z r : ℝ} {k I E D : ℕ}
    {U F H L : ℝ → ℝ} (hr : 0 < r) (hca : c < a) (hab : a < b)
    (hspan : b - c ≤ price k D * r) (hz : Tendsto U (𝓝[>] c) (𝓝 z))
    (hder : ∀ y ∈ Ioo c b, HasDerivAt F (U y) y)
    (hform : ∀ y ∈ Ioo c b, HasDerivAt F (H y + L y) y)
    (hi : ∀ y ∈ Ioo c b, |H y - H c| ≤ price k I * r^2)
    (he : ∀ y ∈ Ioo c b, |L y - L c| ≤ price k E * r^2) :
    |∫ y in a..b, U y - z| ≤ price k (1+(1+(I+E))+D) * r^3 := by
  let V := H c + L c
  let B := (price k I + price k E)*r^2
  have hbig (y : ℝ) (hy : y ∈ Ioo c b) : |U y - V| ≤ B := by
    rw [(hder y hy).unique (hform y hy),show H y + L y - V = (H y-H c)+(L y-L c) by
      unfold V; ring]
    exact (abs_add_le _ _).trans ((add_le_add (hi y hy) (he y hy)).trans_eq (add_mul _ _ _).symm)
  have hlim : |z-V| ≤ B := by
    apply le_of_tendsto (hz.sub_const V).abs
    filter_upwards [Ioo_mem_nhdsGT (hca.trans hab)] with y hy using hbig y hy
  have hne : ∀ᵐ y : ℝ, y ≠ b := by rw [ae_iff]; simp
  have hraw : ‖∫ y in a..b, U y-z‖ ≤ 2*B*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hne] with y hy hy'
    rw [uIoc_of_le hab.le] at hy'
    have h := hbig y ⟨hca.trans hy'.1,lt_of_le_of_ne hy'.2 hy⟩
    rw [Real.norm_eq_abs,show U y-z=(U y-V)-(z-V) by ring]
    exact (abs_sub _ _).trans ((add_le_add h hlim).trans_eq (two_mul B).symm)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab.le)] at hraw
  have hp := ((Small.two k).mul ((Small.paid k I).add (Small.paid k E))).mul (Small.paid k D)
  have hB : 0 ≤ B := mul_nonneg (add_nonneg (price_pos _ _).le (price_pos _ _).le) (sq_nonneg _)
  calc
    _ ≤ 2*B*(price k D*r) := hraw.trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hca.le b).trans hspan) (by positivity))
    _ = (2*(price k I+price k E)*price k D)*r^3 := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.2 (by positivity)

theorem moving_of_secant (h : Inputs) (cells : SecantCellsStatement)
    (geometry : SecantGeometryStatement) (charges : SecantChargesStatement)
    (trace : SecantTraceStatement) (derivative : SecantDerivativeStatement)
    (hessian : SecantHessianStatement) (triangles : SecantTrianglesStatement)
    (choice : SecantChoiceStatement) (inside : SecantInsideStatement)
    (outside : SecantOutsideStatement) : MovingStatement := by
  intro P
  obtain ⟨G,hg⟩ := h.geo P
  obtain ⟨B,hb⟩ := h.moments P
  obtain ⟨D,hd⟩ := geometry h.shared.norm P G
  obtain ⟨H,hH⟩ := secantWindow_of_parts hessian triangles P.β P.hβ
  obtain ⟨I,hi⟩ := inside P H hH D B
  obtain ⟨E,he⟩ := outside choice P D B
  let C := 1+(1+(I+E))+D
  refine ⟨C,?_⟩
  filter_upwards [hg,hb,h.charts P] with b hg hb hc
  filter_upwards [hg,hb,hc] with n hg hb hc
  intro X hbx hnx s hs
  have hG := hg X hbx hnx
  have hB := hb X hbx hnx
  have hC := hc X hbx hnx
  have hT := trace h.shared.norm h.shared.move P G X hG hC s hs
  let _ := hG.finite
  let K := price s.length C * X.r^3
  have hr := secant_radius_pos X
  have hK : 0 ≤ K := mul_nonneg (price_pos _ _).le (by positivity)
  refine ((cells P G X hG).1 (X.secError s) K).mp
    (secant_bill hT.measurable (integrable_const K) ?_ ?_)
  · filter_upwards [secant_base X] with x hx
    have d := hd X hG hC s hs x hx
    have q := charges h.shared.norm P G B X hG hC hB s hs x hx
    rw [← (hT.integral x hx).2]
    exact secant_bound hr d.bottom d.order d.span (hT.limit x hx) (hT.deriv x hx)
      (derivative h.shared.norm P G X hG hC s hs x hx)
      (hi X s x d q) (he X s x d q)
  · rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hK hG.mass_le

private theorem secant_left_bound {P : Parameters} {X : Sample P} {s : History.Word}
    {x : ℝ} {D B C : ℕ} (d : X.SecantData s x D) (q : X.SecantCharges s x B)
    (e : Bool) (hg : |oneSpinGap X.D (X.mark (row s) e x)| ≤
      price s.length C * (X.r^2+X.secOmega x)) :
    |X.left (row s) e x| ≤
      X.r * price s.length (C+(B+D)) * (X.r^2+X.secOmega x) := by
  have hz : X.secPos s x e ∈ Icc (X.secCut s x) (X.secPos s x true) := by
    cases e
    · exact ⟨d.bottom.le,d.order.le⟩
    · exact ⟨(d.bottom.trans d.order).le,le_rfl⟩
  have hq := (q.current e).trans (mul_le_mul_of_nonneg_left (d.localPair _ hz) (price_pos _ _).le)
  rw [Sample.left,abs_mul]
  refine (mul_le_mul hg hq (abs_nonneg _) ((abs_nonneg _).trans hg)).trans_eq ?_
  simp only [price,Nat.add_mul,pow_add]
  ring

theorem left_of_secant (h : Inputs) (cells : SecantCellsStatement)
    (geometry : SecantGeometryStatement) (charges : SecantChargesStatement)
    (gap : SecantGapStatement) : LeftStatement := by
  intro P
  obtain ⟨G,hg⟩ := h.geo P
  obtain ⟨B,hb⟩ := h.moments P
  obtain ⟨D,hd⟩ := geometry h.shared.norm P G
  obtain ⟨C,hgaps⟩ := gap h.shared.norm h.shared.expand P G
  refine ⟨C+(B+D),?_⟩
  filter_upwards [hg,hb,h.charts P] with b hg hb hc
  filter_upwards [hg,hb,hc] with n hg hb hc
  intro X hbx hnx s hs e
  have hG := hg X hbx hnx
  have hB := hb X hbx hnx
  have hC := hc X hbx hnx
  let _ := hG.finite
  obtain ⟨hm,hgap⟩ := hgaps X hG hC s hs e
  obtain ⟨hw,heq⟩ := (cells P G X hG).2
  let K := price s.length (C+(B+D))
  refine secant_bill hm (((integrable_const (X.r^2)).add hw).const_mul (X.r*K)) ?_ ?_
  · filter_upwards [secant_base X] with x hx
    exact secant_left_bound (hd X hG hC s hs x hx)
      (charges h.shared.norm P G B X hG hC hB s hs x hx) e (hgap x hx)
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hw,heq,integral_const,smul_eq_mul]
    have hs' : X.χ.real univ * X.r^2 ≤ X.r^2 := mul_le_of_le_one_left (sq_nonneg _) hG.mass_le
    exact (mul_le_mul_of_nonneg_left (add_le_add hs' (le_refl X.W))
      (mul_nonneg (secant_radius_pos X).le (price_pos s.length (C+(B+D))).le)).trans_eq
      (mul_assoc _ _ _)

end
end SKSharp.Low
