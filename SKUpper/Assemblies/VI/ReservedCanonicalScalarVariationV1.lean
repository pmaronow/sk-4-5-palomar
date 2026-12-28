module
public import SKUpper.Assemblies.VI.ReservedCanonicalScalarPaidModelValidV1
public import SKUpper.Assemblies.VI.ReservedScalarPaidTransitionVariationV1

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped ENNReal

namespace SKUpper.Route

open Marked.NativeSchedule

theorem canonicalShapePoint_scalarPairMoment_variation
    {D : Trial} {I : Type} [MeasurableSpace I] {choices : SourceChoices D}
    (rows : RowKernelStatement) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (C : ℝ) (hC : 1 ≤ C) (block : ScalarConnectedBlockVariation D 0 C)
    {F : HistoryFamily I 4} (J : RowIndex choices F) (g : AllGeometry choices)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (l r : Fin 4) (B : Finset (Fin 3)) (f : ℝ → ℝ)
    (read : ∀ t ∈ s, f t =
      scalarPairMoment D (scheduledRowMovesV1 (J.row g) (shapePoint x a b (w t))).reservedSummand l r B) :
    eVariationOn f s ≤ ENNReal.ofReal (C * 36) := by
  let X := canonicalTemplateScalarSummand J x
  let T := scalarOccupiedForkTree X.history.original.tree (reservedScalarPairOccurrences X l r B)
  rcases canonicalShapePoint_scalarPairMoment_paidModelValid rows clock mass J g x a b s w hw domain l r B f read with
    ⟨c,he⟩ | ⟨ref,lo,hi,_,count,valid,he⟩
  · rw [eVariationOn.eq_of_eqOn he]
    simp [eVariationOn]
  · let φ := fun t : ℝ => varianceMap D (freeQuantile D t)
    let value := fun q => T.evalPaidInterval D 0 ref lo hi q 0 0
    have hmono : Monotone φ :=
      clock.2.2.2.2.1.monotone.comp (QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s)
    rw [eVariationOn.eq_of_eqOn (show EqOn f (value ∘ φ) s from he)]
    apply (eVariationOn.comp_le_of_monotoneOn value φ (hmono.monotoneOn s)
      (fun _ ht => mem_image_of_mem φ ht)).trans
    apply (T.evalPaidInterval_variation D (responseScalarRow_admissibleV5 D clock mass)
      0 C hC block ref lo hi (φ '' s) 0 valid 0).trans
    apply ENNReal.ofReal_le_ofReal
    have hcount : (T.paidFactorCount lo hi : ℝ) ≤ 6 := by exact_mod_cast count
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2).trans_eq (by norm_num)) (zero_le_one.trans hC)

end SKUpper.Route
