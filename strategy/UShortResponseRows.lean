module
public import UShortRecurrence

@[expose] public section

open MeasureTheory Filter

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.History

structure ShortResponseValues (T : Type*) where
  value : Word → T → ℝ
  linear : Word → Bool → T → ℝ
  zeroCurrent : Word → Bool → T → ℝ
  oneCurrent : Word → Bool → T → ℝ
  twoCurrent : Word → Bool → T → ℝ
  cubic : Word → Bool → T → ℝ
  stationarityLeft : Word → Bool → T → ℝ
  movingLinear : Word → T → ℝ
  zeroScaled : Word → T → ℝ
  zeroUnscaled : Word → T → ℝ
  oneError : Word → Bool → T → ℝ

variable {T : Type*} [MeasurableSpace T]

def sideDifference (f : Word → Bool → T → ℝ) (w : Word) : T → ℝ := f w true-f w false

structure ShortResponseEquation (χ : Measure T) (R : ShortResponseValues T)
    (δ : ℕ → T → ℝ) (κ W : ℝ) (d : ℕ) : Prop where
  stationary : ∀ w : Word, w.length ≤ d → ∀ b, ∀ᵐ z ∂χ,
    R.stationarityLeft w b z = R.linear w b z+R.zeroCurrent w b z+R.oneCurrent w b z+
      R.twoCurrent w b z+R.cubic w b z
  linearDifference : ∀ w : Word, w.length ≤ d → ∀ᵐ z ∂χ,
    sideDifference R.linear w z = δ w.length z*(R.value w z+R.movingLinear w z)
  zeroDifference : ∀ w : Word, w.length ≤ d → ∀ᵐ z ∂χ,
    sideDifference R.zeroCurrent w z = R.zeroUnscaled w z+δ w.length z*R.zeroScaled w z
  oneReadout : ∀ w : Word, w.length ≤ d → ∀ b, ∀ᵐ z ∂χ,
    R.oneCurrent w b z = κ*W*R.value (b::w) z+R.oneError w b z

def ShortResponseValues.scaled (R : ShortResponseValues T) (w : Word) : T → ℝ :=
  -R.movingLinear w-R.zeroScaled w

def ShortResponseValues.unscaled (R : ShortResponseValues T) (w : Word) : T → ℝ :=
  sideDifference R.stationarityLeft w-R.zeroUnscaled w-sideDifference R.oneError w-
    sideDifference R.twoCurrent w-sideDifference R.cubic w

theorem ShortResponseEquation.row {χ : Measure T} {R : ShortResponseValues T}
    {δ : ℕ → T → ℝ} {κ W : ℝ} {d : ℕ} (e : ShortResponseEquation χ R δ κ W d)
    (w : Word) (hw : w.length ≤ d) : ∀ᵐ z ∂χ,
    δ w.length z*R.value w z+κ*W*split R.value w z = δ w.length z*R.scaled w z+R.unscaled w z := by
  filter_upwards [e.stationary w hw true,e.stationary w hw false,e.linearDifference w hw,
    e.zeroDifference w hw,e.oneReadout w hw true,e.oneReadout w hw false] with z hP hM hA hB hT hF
  simp only [ShortResponseValues.scaled,ShortResponseValues.unscaled,sideDifference,split,
    Pi.sub_apply,Pi.neg_apply] at *
  linarith only [hP,hM,hA,hB,hT,hF]

structure ShortResponsePrice (χ : Measure T) (R : ShortResponseValues T)
    (w : Word) (L₁ L₂ E₀ E₁ E₂ E₃ E₄ : ℝ) : Prop where
  moving : Integrable (R.movingLinear w) χ ∧ listAbs χ (R.movingLinear w) ≤ L₁
  zeroScaled : Integrable (R.zeroScaled w) χ ∧ listAbs χ (R.zeroScaled w) ≤ L₂
  left : ∀ b, Integrable (R.stationarityLeft w b) χ ∧ listAbs χ (R.stationarityLeft w b) ≤ E₀
  zeroUnscaled : Integrable (R.zeroUnscaled w) χ ∧ listAbs χ (R.zeroUnscaled w) ≤ E₁
  oneError : ∀ b, Integrable (R.oneError w b) χ ∧ listAbs χ (R.oneError w b) ≤ E₂
  twoCurrent : ∀ b, Integrable (R.twoCurrent w b) χ ∧ listAbs χ (R.twoCurrent w b) ≤ E₃
  cubic : ∀ b, Integrable (R.cubic w b) χ ∧ listAbs χ (R.cubic w b) ≤ E₄

theorem ShortResponsePrice.scaled {χ : Measure T} {R : ShortResponseValues T} {w : Word}
    {L₁ L₂ E₀ E₁ E₂ E₃ E₄ : ℝ} (p : ShortResponsePrice χ R w L₁ L₂ E₀ E₁ E₂ E₃ E₄) :
    Integrable (R.scaled w) χ ∧ listAbs χ (R.scaled w) ≤ L₁+L₂ := by
  have h₁ : listAbs χ (-R.movingLinear w) = listAbs χ (R.movingLinear w) := by
    simp only [listAbs,Pi.neg_apply,abs_neg]
  exact ⟨p.moving.1.neg.sub p.zeroScaled.1, (listAbs_sub p.moving.1.neg p.zeroScaled.1).trans
    (add_le_add (h₁.trans_le p.moving.2) p.zeroScaled.2)⟩

theorem sideDifference_paid {χ : Measure T} {R : Word → Bool → T → ℝ} {w : Word} {E : ℝ}
    (h : ∀ b, Integrable (R w b) χ ∧ listAbs χ (R w b) ≤ E) :
    Integrable (sideDifference R w) χ ∧ listAbs χ (sideDifference R w) ≤ 2*E := by
  exact ⟨(h true).1.sub (h false).1, (listAbs_sub (h true).1 (h false).1).trans
    ((add_le_add (h true).2 (h false).2).trans_eq (by ring))⟩

theorem ShortResponsePrice.unscaled {χ : Measure T} {R : ShortResponseValues T} {w : Word}
    {L₁ L₂ E₀ E₁ E₂ E₃ E₄ : ℝ} (p : ShortResponsePrice χ R w L₁ L₂ E₀ E₁ E₂ E₃ E₄) :
    Integrable (R.unscaled w) χ ∧ listAbs χ (R.unscaled w) ≤ 2*E₀+E₁+2*E₂+2*E₃+2*E₄ := by
  have hLeft := sideDifference_paid p.left
  have hOne := sideDifference_paid p.oneError
  have hTwo := sideDifference_paid p.twoCurrent
  have hCubic := sideDifference_paid p.cubic
  have h0 := hLeft.1.sub p.zeroUnscaled.1
  have h1 := h0.sub hOne.1
  have h2 := h1.sub hTwo.1
  refine ⟨h2.sub hCubic.1,?_⟩
  unfold ShortResponseValues.unscaled
  exact (listAbs_sub h2 hCubic.1).trans (add_le_add
    ((listAbs_sub h1 hTwo.1).trans (add_le_add
      ((listAbs_sub h0 hOne.1).trans (add_le_add
        ((listAbs_sub hLeft.1 p.zeroUnscaled.1).trans (add_le_add hLeft.2 p.zeroUnscaled.2))
        hOne.2)) hTwo.2)) hCubic.2)

theorem ShortResponseEquation.step {χ : Measure T} {R : ShortResponseValues T}
    {δ : ℕ → T → ℝ} {κ W : ℝ} {d : ℕ} (e : ShortResponseEquation χ R δ κ W d)
    {h L₁ L₂ E₀ E₁ E₂ E₃ E₄ : ℝ} (hh : 0 < h) (hW : 0 ≤ W) (hκ : |κ| ≤ 2)
    (j : ℕ) (hj : j ≤ d) (hδ : ∀ᵐ z ∂χ, h ≤ δ j z)
    (hZi : Integrable (combine (j+1) R.value) χ)
    (p : ∀ w : Word, w.length=j → ShortResponsePrice χ R w L₁ L₂ E₀ E₁ E₂ E₃ E₄) :
    listAbs χ (combine j R.value) ≤
      (2:ℝ)^j*(L₁+L₂+(2*E₀+E₁+2*E₂+2*E₃+2*E₄)/h)+(2*W/h)*listAbs χ (combine (j+1) R.value) := by
  apply signed_history_short_step χ R.value R.scaled R.unscaled (δ j) hh hW hκ j hδ hZi
    (fun w hw => (p w hw).scaled) (fun w hw => (p w hw).unscaled)
  intro w hw
  simpa only [hw] using e.row w (hw ▸ hj : w.length ≤ d)

end
end SKSharp.UpperFlank
