module
public import SX.Long.Statements.Exterior

namespace SKSharp.Long.Proofs

open MeasureTheory
open scoped Classical

private lemma paid_mk {μ : Measure SKSharp.LongList} {f : SKSharp.LongList → ℝ} {b : ℝ}
    (h1 : Integrable f μ) (h2 : (∫ z, |f z| ∂μ) ≤ b) : SKSharp.Long.Paid μ f b := by
  unfold SKSharp.Long.Paid
  exact ⟨h1, h2⟩

private lemma paid_sum {μ : Measure SKSharp.LongList} {ι : Type} (s : Finset ι)
    (f : ι → SKSharp.LongList → ℝ) (b : ι → ℝ)
    (h : ∀ i ∈ s, SKSharp.Long.Paid μ (f i) (b i)) :
    SKSharp.Long.Paid μ (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, b i) := by
  have hfi : ∀ i ∈ s, Integrable (f i) μ := fun i hi => (h i hi).1
  have hint : ∀ i ∈ s, Integrable (fun z => |f i z|) μ := fun i hi => (hfi i hi).abs
  apply paid_mk (integrable_finsetSum s hfi)
  calc (∫ z, |∑ i ∈ s, f i z| ∂μ)
      ≤ ∫ z, ∑ i ∈ s, |f i z| ∂μ :=
        integral_mono (integrable_finsetSum s hfi).abs (integrable_finsetSum s hint)
          (fun z => Finset.abs_sum_le_sum_abs (fun i => f i z) s)
    _ = ∑ i ∈ s, ∫ z, |f i z| ∂μ := integral_finsetSum s hint
    _ ≤ ∑ i ∈ s, b i := Finset.sum_le_sum fun i hi => (h i hi).2

private lemma paid_add {μ : Measure SKSharp.LongList} {f g : SKSharp.LongList → ℝ} {b c : ℝ}
    (hf : SKSharp.Long.Paid μ f b) (hg : SKSharp.Long.Paid μ g c) :
    SKSharp.Long.Paid μ (fun z => f z + g z) (b + c) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  apply paid_mk (hf1.add hg1)
  calc (∫ z, |f z + g z| ∂μ)
      ≤ ∫ z, (|f z| + |g z|) ∂μ :=
        integral_mono (hf1.add hg1).abs (hf1.abs.add hg1.abs)
          (fun z => abs_add_le (f z) (g z))
    _ = (∫ z, |f z| ∂μ) + ∫ z, |g z| ∂μ := integral_add hf1.abs hg1.abs
    _ ≤ b + c := add_le_add hf2 hg2

private lemma paid_smul {μ : Measure SKSharp.LongList} {f : SKSharp.LongList → ℝ} {b k : ℝ}
    (hk : 0 ≤ k) (h : SKSharp.Long.Paid μ f b) :
    SKSharp.Long.Paid μ (fun z => k * f z) (k * b) := by
  obtain ⟨h1, h2⟩ := h
  apply paid_mk (h1.const_mul k)
  have e : ∀ z, |k * f z| = k * |f z| := fun z => by
    rw [abs_mul, abs_of_nonneg hk]
  simp only [e]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h2 hk

private lemma diff_weighted (d : SKSharp.Long.Row)
    (book : SKSharp.Long.Exterior.Selected → SKSharp.Long.Exterior.Panel)
    (G : SKSharp.Long.Exterior.Selected → SKSharp.LongList → ℝ) :
    SKSharp.Long.diff (SKSharp.Long.Exterior.weighted d book G) =
      fun z => (d.Q.alpha ^ 2 / 8 * (((SKSharp.Long.pool.card.choose 2 : ℕ) : ℝ))⁻¹) *
        ∑ I : SKSharp.Long.Exterior.Selected,
          (SKSharp.Long.diff (G I) z +
            ∑ u : SKSharp.LongTwig.Choice,
              SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d (book I) u) z) := by
  funext z
  simp only [SKSharp.Long.diff, SKSharp.Long.Exterior.weighted,
    SKSharp.Long.Exterior.block, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma final_ineq (α2 t c : ℝ) (hc : 0 ≤ c) (ht : (10:ℝ) ^ 12 ≤ t) (hα : α2 ≤ t) :
    (α2 / 8 * (6:ℝ)⁻¹) * (6 * (t ^ 6 * c + 16 * (t ^ 5 * c))) ≤ t ^ 8 * c := by
  have e0 : (α2 / 8 * (6:ℝ)⁻¹) * (6 * (t ^ 6 * c + 16 * (t ^ 5 * c)))
      = α2 / 8 * (t ^ 6 * c + 16 * (t ^ 5 * c)) := by ring
  rw [e0]
  have ht0 : 0 ≤ t := by linarith
  have hX : 0 ≤ t ^ 6 * c + 16 * (t ^ 5 * c) :=
    add_nonneg (mul_nonneg (pow_nonneg ht0 6) hc)
      (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg ht0 5) hc))
  have h1 : α2 / 8 * (t ^ 6 * c + 16 * (t ^ 5 * c))
      ≤ t / 8 * (t ^ 6 * c + 16 * (t ^ 5 * c)) :=
    mul_le_mul_of_nonneg_right (by linarith) hX
  have h2 : 0 ≤ t ^ 2 - t / 8 - 2 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht)]
  have h3 : 0 ≤ t ^ 6 * (t ^ 2 - t / 8 - 2) := mul_nonneg (pow_nonneg ht0 6) h2
  have h4 : 0 ≤ c * (t ^ 6 * (t ^ 2 - t / 8 - 2)) := mul_nonneg hc h3
  have e2 : t ^ 8 * c - t / 8 * (t ^ 6 * c + 16 * (t ^ 5 * c))
      = c * (t ^ 6 * (t ^ 2 - t / 8 - 2)) := by ring
  linarith [h1, h4, e2]

public theorem ExteriorPoolEstimate : SKSharp.Long.Exterior.PoolEstimateStatement := by
  unfold SKSharp.Long.Exterior.PoolEstimateStatement
  intro d t hd book _hbook G hG hgroup
  have hpool : SKSharp.Long.pool.card = 4 := by simp [SKSharp.Long.pool]
  have h6 : SKSharp.Long.pool.card.choose 2 = 6 := by
    rw [hpool]
    decide
  have hκ : (((SKSharp.Long.pool.card.choose 2 : ℕ) : ℝ))⁻¹ = (6:ℝ)⁻¹ := by
    rw [h6]
    norm_num
  have hsel : (Finset.univ : Finset SKSharp.Long.Exterior.Selected).card = 6 := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, h6]
  have hc16 : (Finset.univ : Finset SKSharp.LongTwig.Choice).card = 16 := by
    decide
  have hF : ∀ I : SKSharp.Long.Exterior.Selected,
      SKSharp.Long.Paid d.π
        (fun z => SKSharp.Long.diff (G I) z +
          ∑ u : SKSharp.LongTwig.Choice,
            SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d (book I) u) z)
        (t ^ 6 * SKSharp.Long.Exterior.cost d +
          ∑ u : SKSharp.LongTwig.Choice, t ^ 5 * SKSharp.Long.Exterior.cost d) := by
    intro I
    exact paid_add (hG I)
      (paid_sum Finset.univ
        (fun u => SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d (book I) u))
        (fun _ => t ^ 5 * SKSharp.Long.Exterior.cost d)
        (fun u _ => hgroup I u))
  have hbound : ∑ I : SKSharp.Long.Exterior.Selected,
      (t ^ 6 * SKSharp.Long.Exterior.cost d +
        ∑ u : SKSharp.LongTwig.Choice, t ^ 5 * SKSharp.Long.Exterior.cost d)
      = 6 * (t ^ 6 * SKSharp.Long.Exterior.cost d +
          16 * (t ^ 5 * SKSharp.Long.Exterior.cost d)) := by
    simp only [Finset.sum_const, hsel, hc16, nsmul_eq_mul]
    push_cast
    ring
  have hk : (0:ℝ) ≤ d.Q.alpha ^ 2 / 8 * (6:ℝ)⁻¹ := by positivity
  have hsum := paid_sum (Finset.univ : Finset SKSharp.Long.Exterior.Selected)
    (fun I z => SKSharp.Long.diff (G I) z +
      ∑ u : SKSharp.LongTwig.Choice,
        SKSharp.Long.diff (SKSharp.Long.Exterior.groupedAt d (book I) u) z)
    (fun _ => t ^ 6 * SKSharp.Long.Exterior.cost d +
      ∑ u : SKSharp.LongTwig.Choice, t ^ 5 * SKSharp.Long.Exterior.cost d)
    (fun I _ => hF I)
  have key := paid_smul hk hsum
  have hfin : (d.Q.alpha ^ 2 / 8 * (6:ℝ)⁻¹) *
      ∑ I : SKSharp.Long.Exterior.Selected,
        (t ^ 6 * SKSharp.Long.Exterior.cost d +
          ∑ u : SKSharp.LongTwig.Choice, t ^ 5 * SKSharp.Long.Exterior.cost d)
      ≤ t ^ 8 * SKSharp.Long.Exterior.cost d := by
    rw [hbound]
    exact final_ineq _ _ _ hd.scale.rate.1 hd.scale.large hd.scale.par.2.2.2
  rw [diff_weighted d book G, hκ]
  unfold SKSharp.Long.Paid
  exact ⟨key.1, key.2.trans hfin⟩

end SKSharp.Long.Proofs
