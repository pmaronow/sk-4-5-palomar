module
public import SX.Long.Statements.Pin

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.Long
noncomputable section

theorem planted_of_gradient (a : DensityStatement) (b : GradientStatement)
    (c : TraceBoundStatement) : PlantedStatement := by
  intro D i t h χ hχ L f hf
  have hd := a D i χ hχ
  obtain ⟨hi,hp⟩ := b D i t h χ hχ L f hf hd
  exact ⟨hi,hp.trans (c D i χ h.moment hχ hd L hf.pos).2⟩

theorem transfer_of_mismatch (a : TestBoundsStatement) (b : MismatchStatement)
    (c : LongitudinalStatement) (e : CenteringStatement) : TransferStatement := by
  intro D i t h χ hχ L f hf
  have := hχ.finite
  obtain ⟨hr,hs,_⟩ := a D i t h χ hχ L f hf
  obtain ⟨hm,hi,hp⟩ := b D i t h χ hχ L f hf
  obtain ⟨hj,hk⟩ := c D i t h χ hχ
  obtain ⟨hu,hv⟩ := e D i t h χ hχ L f hf hr hs hm hi
  refine ⟨hu,hv.trans ?_⟩
  have hz := integral_mono_of_nonneg
    (.of_forall fun z => integral_nonneg fun ω => sq_nonneg (mismatch D f z ω))
    (hj.const_mul (8*L^2)) (.of_forall fun z => (hp z).2)
  rw [integral_const_mul] at hz
  exact (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hk (by positivity)))
    measureReal_nonneg).trans_eq (by unfold rate; ring)

theorem raw_of_prices (a : TestBoundsStatement) (b : PlantedStatement)
    (c : TransferStatement) : RawStatement := by
  intro D i t h χ hχ L f hf
  obtain ⟨hi,hp⟩ := b D i t h χ hχ L f hf
  obtain ⟨hj,hq⟩ := c D i t h χ hχ L f hf
  have hsum := (hi.const_mul 2).add (hj.const_mul 2)
  have hbound : ∀ᵐ ω ∂Path.law D,
      average χ (longCenteredTest D f) ω ^ 2 ≤
      2*(average χ (scoreTest D f) ω)^2 +
        2*(average χ (longCenteredTest D f) ω - average χ (scoreTest D f) ω)^2 :=
    .of_forall fun ω => by
      nlinarith only [sq_nonneg (average χ (longCenteredTest D f) ω - 2*average χ (scoreTest D f) ω)]
  have hh := (a D i t h χ hχ L f hf).1
  have := hχ.finite
  have hm := hh.1.stronglyMeasurable.integral_prod_left' (μ:=χ)
  refine ⟨hh,hsum.mono' (hm.pow 2).aestronglyMeasurable ?_,?_⟩
  · filter_upwards [hbound] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  · have hz := integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hsum hbound
    erw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul] at hz
    have h0 : 0 ≤ rate D i χ L := by
      unfold rate
      exact div_nonneg (mul_nonneg (sq_nonneg L) measureReal_nonneg) (mul_pos h.pos h.v.1).le
    have h1 : 64 ≤ t := h.large
    have h2 : 4096 ≤ t^2 := by nlinarith
    have h3 : 2*64 + 2*(16*t^2) ≤ t^4 := by nlinarith [sq_nonneg (t^2-32)]
    exact hz.trans ((add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))).trans
      (by simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right h3 h0))

theorem raw_of_pin (h : PinLeavesStatement) : RawStatement := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact raw_of_prices d (planted_of_gradient a b c) (transfer_of_mismatch d e f g)

end
end SKSharp.Long
