module
public import SKUpper.Statements.III.NonreservedResponseIntegrabilityV3

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace SKUpper

private theorem signedNonreservedSum_abs_le (D : Trial) (π : Measure (Level × Level)) :
    |signedNonreservedSum D π| ≤ nonreservedAbsoluteSum D π := by
  unfold signedNonreservedSum nonreservedAbsoluteSum nonreservedCoreAbsoluteSum
    nonreservedSiteAbsoluteSum
  have hs := Finset.abs_sum_le_sum_abs (fun i => signedClassIntegral D i π) nonreservedClasses
  have h₁ := abs_add_le (signedColumnDifference D π)
    (signedHigherIntegral D π true - signedHigherIntegral D π false)
  have h₂ := abs_sub (signedHigherIntegral D π true) (signedHigherIntegral D π false)
  have h₃ := abs_sub (signedSiteIntegral D π true) (signedSiteIntegral D π false)
  have h₄ := abs_add_le (signedColumnDifference D π +
    (signedHigherIntegral D π true - signedHigherIntegral D π false))
    (signedSiteIntegral D π true - signedSiteIntegral D π false)
  have h₅ := abs_add_le (signedColumnDifference D π +
    (signedHigherIntegral D π true - signedHigherIntegral D π false) +
    (signedSiteIntegral D π true - signedSiteIntegral D π false))
    (∑ c ∈ nonreservedClasses, signedClassIntegral D c π)
  linarith

private theorem sum_nonreserved_add_reserved (f : Fin 13 → ℝ) :
    ∑ c, f c = (∑ c ∈ nonreservedClasses, f c) + f 3 + f 6 := by
  have h₃ := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ (3 : Fin 13))
  have h₆ := Finset.sum_erase_add (s := Finset.univ.erase (3 : Fin 13)) f
    (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (6 : Fin 13)⟩)
  unfold nonreservedClasses
  linarith

theorem nonreservedResponseOn_of_integrable {D : Trial} {X : IndexedTest}
    (hterms : NonreservedResponseIntegrabilityOn D (orderedTest X))
    (hcolumn : Integrable (fun z => responseWeight D z *
      (columnResponse D z.2 z.2 - columnResponse D z.1 z.2)) (orderedTest X))
    (hhigher : ∀ b : Bool, Integrable
      (fun z => responseWeight D z * orderedEvaluation b (orderedHigher D) z) (orderedTest X))
    (hpartition : ∀ᵐ z ∂orderedTest X,
      (∑ c : Fin 13, signedClassIntegrand D c z) =
        orderedQuadratic D z.2 z.2 - orderedQuadratic D z.1 z.2) :
    NonreservedResponseOn D X := by
  let π := orderedTest X
  let w := responseWeight D
  let col := fun z : Level × Level => w z * (columnResponse D z.2 z.2 - columnResponse D z.1 z.2)
  let high := fun b z => w z * orderedEvaluation b (orderedHigher D) z
  let site := fun b z => w z * orderedEvaluation b (orderedSiteError D) z
  let row := fun c z => w z * signedClassIntegrand D c z
  have hcol : Integrable col π := hcolumn
  have hhigh : Integrable (fun z => high true z - high false z) π :=
    (hhigher true).sub (hhigher false)
  have hsite : Integrable (fun z => site true z - site false z) π :=
    (hterms.site true).sub (hterms.site false)
  have hrows : Integrable (fun z => ∑ c : Fin 13, row c z) π :=
    integrable_finsetSum _ (fun c _ => hterms.classes c)
  refine ⟨?_, signedNonreservedSum_abs_le D π⟩
  calc
    recoveryTerm D X =
        ∫ z, col z + (high true z - high false z) + (site true z - site false z) +
          ∑ c : Fin 13, row c z ∂π := by
      unfold recoveryTerm commonDifference
      apply integral_congr_ae
      filter_upwards [hpartition] with z hz
      simp only [col, high, site, row, orderedEvaluation, Bool.false_eq_true,
        ite_false, ite_true, orderedSiteError]
      rw [← Finset.mul_sum, hz]
      change w z * (multiplierGap D z.2 * clippedCovariance D z.2 z.2 -
        multiplierGap D z.1 * clippedCovariance D z.1 z.2) = _
      ring
    _ = signedNonreservedSum D π + signedClassIntegral D 3 π + signedClassIntegral D 6 π := by
      have hch : Integrable (fun z => col z + (high true z - high false z)) π := hcol.add hhigh
      have hchs : Integrable (fun z => col z + (high true z - high false z) +
          (site true z - site false z)) π := hch.add hsite
      have hhigh' (b : Bool) : Integrable (high b) π := hhigher b
      have hsite' (b : Bool) : Integrable (site b) π := hterms.site b
      rw [integral_add hchs hrows, integral_add hch hsite, integral_add hcol hhigh,
        integral_sub (hhigh' true) (hhigh' false), integral_sub (hsite' true) (hsite' false),
        integral_finsetSum _ (f := row) (fun c _ => hterms.classes c)]
      change signedColumnDifference D π + (signedHigherIntegral D π true - signedHigherIntegral D π false) +
        (signedSiteIntegral D π true - signedSiteIntegral D π false) +
        (∑ c : Fin 13, signedClassIntegral D c π) = _
      rw [sum_nonreserved_add_reserved]
      unfold signedNonreservedSum
      ring

theorem nonreservedResponseOn_extractIndexedV2_of_deps
    (hpartition : ClassifySignedTermsSignedClassPartitionStatement)
    (hterms : NonreservedResponseIntegrabilityV3Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput}
    {Kext Δ Cw Cg : ℝ} (hdomain : NonreservedPricingDomainV2 D K tag i E Kext Δ Cw Cg)
    (hcolumn : Integrable (fun z => responseWeight D z *
      (columnResponse D z.2 z.2 - columnResponse D z.1 z.2)) (orderedTest (extractIndexedV2 D E Kext)))
    (hhigher : ∀ b : Bool, Integrable
      (fun z => responseWeight D z * orderedEvaluation b (orderedHigher D) z)
      (orderedTest (extractIndexedV2 D E Kext))) :
    NonreservedResponseOn D (extractIndexedV2 D E Kext) := by
  refine nonreservedResponseOn_of_integrable (hterms D K tag i E Kext Δ Cw Cg hdomain)
    hcolumn hhigher ?_
  obtain ⟨hfive, _, _, _, _, _, _, _, _, _, hpairs, _, _⟩ := hdomain.1.1
  filter_upwards [hpairs] with z hz
  exact (hpartition D K tag z.1 z.2 hfive hz.1 hz.2.1 hz.2.2.1.le).2.2.2

end SKUpper
