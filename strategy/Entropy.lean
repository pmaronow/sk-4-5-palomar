module
public import Cascade

@[expose] public section

open MeasureTheory Real FourPapersCommon
namespace SKSharp.Entropy
noncomputable section

def test (x : ℝ) := 1 + x + x^2

theorem testPos (x : ℝ) : 0 < test x := by
  unfold test
  nlinarith [sq_nonneg (2*x+1)]

theorem testBound (x : ℝ) : x - x^2 ≤ log (test x) := by
  have hp := testPos x
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hx : x - x^2 ≤ 1 - (test x)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
    unfold test
    nlinarith [sq_nonneg (x^2), sq_nonneg x]
  linarith

variable {S I : Type*} [Fintype S] [Fintype I] [Nonempty S]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  {a b c : ℕ → ℝ} {d : ℝ}

theorem oneSided (V : S → ℝ) (L : ℕ → Reciprocal.Direction I S)
    (h : ∀ i, Reciprocal.Compatible d (a i) (b i) (c i))
    (p j : ℕ) (H : FiniteStateField S) (X : S × S → ℝ) (t : ℝ) :
    let P := finiteStateCascadeSplitLaw V a L p j H
    let Q := finiteStateCascadeSplitLaw V b L p j H
    t*((∫ z, X z ∂P) - ∫ z, X z ∂Q) -
      t^2*((∫ z, X z ^ 2 ∂P) + ∫ z, X z ^ 2 ∂Q) ≤
      2 * Reciprocal.cost V L d a b c (p+j) H := by
  intro P Q
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_finiteStateCascadeSplitLaw V a
    (fun i => (h i).aPos.le) L p j H
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_finiteStateCascadeSplitLaw V b
    (fun i => (h i).bPos.le) L p j H
  let f := fun z => t*X z - (t*X z)^2
  let g := fun z => test (t*X z)
  have hq := log_le_sub_one_of_pos (Reciprocal.positiveMean (P := Q) (v := g)
    Integrable.of_finite (fun _ => testPos _))
  have hc : (∫ z, f z ∂P) ≤ log (∫ z, g z ∂Q) + 2*Reciprocal.cost V L d a b c (p+j) H :=
    Reciprocal.split V L h p j H f g (fun _ => testPos _) (fun _ => testBound _)
  have hu := hc.trans (add_le_add hq le_rfl)
  simp only [f,g,test,mul_pow] at hu
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul] at hu
  linarith only [hu]

theorem optimize {D C H : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, t*D - t^2*C ≤ H) : D^2 ≤ 4*C*H := by
  obtain hc | hc := hc.eq_or_lt
  · by_cases hd : D = 0
    · simp [← hc,hd]
    · have hb := h ((H+1)/D)
      rw [div_mul_cancel₀ _ hd, ← hc] at hb
      linarith
  · have hb := h (D/(2*C))
    field_simp at hb
    linarith

theorem clockBound {D r b K : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hb : 1 ≤ b)
    (hK : 0 ≤ K)
    (h : D^2 ≤ K * (r/b^3)^2 / r^3 *
      (1/b^11 * (r*b^4)^2 * D + (1/b^11)^2 * (r*b^4)^3)) :
    D ≤ (2*K+1)*r/b^8 := by
  have hb' : 0 < b := by linarith
  have hz : 0 ≤ D*b^8/r := by positivity
  have hw : (D*b^8/r)^2 ≤ K * ((D*b^8/r)/b + 1) := by
    rw [div_pow,mul_pow]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (by positivity : (0:ℝ) ≤ (b^8)^2)) (sq_nonneg r)).trans ?_
    exact le_of_eq (by field_simp)
  let z := D*b^8/r
  have hm : z^2 ≤ K*(z+1) := hw.trans
    (mul_le_mul_of_nonneg_left (add_le_add (div_le_self hz hb) le_rfl) hK)
  have hf : z ≤ 2*K+1 := by
    by_cases ha : z ≤ 1
    · linarith
    · have ht := mul_le_mul_of_nonneg_left (show z+1 ≤ 2*z by linarith) hK
      nlinarith [hm.trans ht]
  exact (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀ hr).mp hf)

end
end SKSharp.Entropy
