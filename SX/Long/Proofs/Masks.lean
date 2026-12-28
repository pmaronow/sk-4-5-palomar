module
public import SX.Long.Statements.Projection

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set

private theorem lpNorm_two_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg : Measurable g) :
    lpNorm g 2 P ^ 2 = ∫ x, (g x) ^ 2 ∂P := by
  have h : lpNorm g 2 P = Real.sqrt (∫ x, (g x) ^ 2 ∂P) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]
  rw [h, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

private theorem restrict_listLaw {D : SKUpper.Trial} {i : ℕ} {χ : Measure LongList}
    (h : ListLaw D i χ) (E : Set LongList) : ListLaw D i (χ.restrict E) := by
  have hfin : IsFiniteMeasure χ := h.finite
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [measureReal_restrict_apply_univ]
    exact (measureReal_mono (subset_univ E)).trans h.small
  · exact (Measure.map_mono_of_aemeasurable Measure.restrict_le_self
      measurable_fst.aemeasurable).trans h.fst
  · exact (Measure.map_mono_of_aemeasurable Measure.restrict_le_self
      measurable_snd.aemeasurable).trans h.snd
  · exact ae_restrict_of_ae h.order

public theorem Masks : SKSharp.Long.MasksStatement := by
  intro hRaw D i t hB χ hLaw L f hT
  have hfin : IsFiniteMeasure χ := hLaw.finite
  have hQ : 0 < SKSharp.Long.mass D * SKUpper.bandValue D.s i :=
    mul_pos hB.pos hB.v.1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = L ^ 2 / (SKSharp.Long.mass D * SKUpper.bandValue D.s i) :=
    ⟨_, rfl⟩
  have hc : 0 ≤ c := by
    rw [hcdef]; exact div_nonneg (sq_nonneg L) hQ.le
  have hrate_eq : ∀ ψ : Measure LongList,
      SKSharp.Long.rate D i ψ L = c * ψ.real univ := by
    intro ψ
    rw [hcdef]
    unfold SKSharp.Long.rate
    ring
  have hrate0 : 0 ≤ SKSharp.Long.rate D i χ L := by
    rw [hrate_eq]; exact mul_nonneg hc measureReal_nonneg
  have hR2 : (SKSharp.Long.pinRadius D i t χ L) ^ 2 = t ^ 4 * (c * χ.real univ) := by
    unfold SKSharp.Long.pinRadius
    rw [mul_pow, Real.sq_sqrt hrate0, hrate_eq]
    ring
  have hR0 : 0 ≤ SKSharp.Long.pinRadius D i t χ L := by
    unfold SKSharp.Long.pinRadius
    exact mul_nonneg (sq_nonneg t) (Real.sqrt_nonneg _)
  show SKUpper.MaskedPinBound χ (Path.law D) (SKSharp.longCenteredTest D f)
    (SKSharp.Long.pinRadius D i t χ L)
  unfold SKUpper.MaskedPinBound
  refine ⟨hR0, fun n E hE hdisj => ?_⟩

  have hpart : ∀ j : Fin n,
      lpNorm (fun x => ∫ z, SKSharp.longCenteredTest D f z x ∂(χ.restrict (E j))) 2
        (Path.law D) ^ 2 ≤ t ^ 4 * (c * (χ.restrict (E j)).real univ) := by
    intro j
    obtain ⟨hBd, hSq⟩ := hRaw D i t hB (χ.restrict (E j)) (restrict_listLaw hLaw (E j)) L f hT
    obtain ⟨_hint, hle⟩ := hSq
    have hmeas : Measurable
        (fun x => ∫ z, SKSharp.longCenteredTest D f z x ∂(χ.restrict (E j))) := by
      have h1 : StronglyMeasurable
          (fun p : Path.Point D × LongList => SKSharp.longCenteredTest D f p.2 p.1) :=
        (hBd.1.comp measurable_swap).stronglyMeasurable
      exact h1.integral_prod_right'.measurable
    calc lpNorm (fun x => ∫ z, SKSharp.longCenteredTest D f z x ∂(χ.restrict (E j))) 2
          (Path.law D) ^ 2
        = ∫ x, (∫ z, SKSharp.longCenteredTest D f z x ∂(χ.restrict (E j))) ^ 2 ∂(Path.law D) :=
          lpNorm_two_sq_eq hmeas
      _ ≤ t ^ 4 * SKSharp.Long.rate D i (χ.restrict (E j)) L := hle
      _ = t ^ 4 * (c * (χ.restrict (E j)).real univ) := by rw [hrate_eq]

  have hsum_le : ∑ j, (χ.restrict (E j)).real univ ≤ χ.real univ := by
    simp only [measureReal_restrict_apply_univ]
    have hU : χ.real (⋃ b ∈ (Finset.univ : Finset (Fin n)), E b) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)), χ.real (E p) :=
      measureReal_biUnion_finset (fun j _ k _ hjk => hdisj hjk) (fun j _ => hE j)
    rw [← hU]
    exact measureReal_mono (subset_univ _)
  have hT4 : 0 ≤ t ^ 4 * c := mul_nonneg (by positivity) hc
  refine (Finset.sum_le_sum (fun j _ => hpart j)).trans ?_
  rw [hR2]
  calc ∑ j, t ^ 4 * (c * (χ.restrict (E j)).real univ)
      = t ^ 4 * c * ∑ j, (χ.restrict (E j)).real univ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ t ^ 4 * c * χ.real univ := mul_le_mul_of_nonneg_left hsum_le hT4
    _ = t ^ 4 * (c * χ.real univ) := mul_assoc _ _ _

end SKSharp.Long.Proofs
