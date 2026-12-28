module
public import UTrimmedCells

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open MeanBinTailsDeps

theorem trimmedCore_compl_mass {ζ : Measure Level} [IsFiniteMeasure ζ] {K m : ℝ}
    (hK : 0 ≤ K) (hζ : ζ ≤ ENNReal.ofReal K • levelLength)
    (hm : 0 ≤ m) (hmass : 2*m ≤ ζ.real univ) :
    ζ.real (trimmedCore ζ m)ᶜ ≤ 2*m := by
  let M := ζ.real univ
  let a := restrictedQuantile ζ m
  let b := restrictedQuantile ζ (M-m)
  have hA : ζ.real (Iic a) = m := quantile_below hK hζ ⟨hm,by linarith only [hm,hmass]⟩
  have hB : ζ.real (Iic b) = M-m :=
    quantile_below hK hζ ⟨by linarith only [hm,hmass],sub_le_self _ hm⟩
  have hLeft : ζ.real (Iio a) ≤ m := (measureReal_mono Iio_subset_Iic_self).trans_eq hA
  have hRight : ζ.real (Ioi b) = m := by
    have he := measureReal_sdiff (μ:=ζ) (subset_univ (Iic b)) measurableSet_Iic
    have hSet : (univ : Set Level) \ Iic b = Ioi b := by ext q; simp
    rw [hSet,hB] at he
    exact he.trans (by ring)
  change ζ.real (Icc a b)ᶜ ≤ _
  have hSet : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
    ext q
    change ¬(a ≤ q ∧ q ≤ b) ↔ q < a ∨ b < q
    rw [not_and_or,not_le,not_le]
  rw [hSet]
  exact (measureReal_union_le _ _).trans (by linarith only [hLeft,hRight])

theorem trimmedCell_removed_mass {ν : Measure Level} [IsFiniteMeasure ν] {W m K : ℝ}
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hν : ν ≤ ENNReal.ofReal K • levelLength)
    (i : ℕ) : (cellLaw ν W i).real (trimmedCarrier ν W m)ᶜ ≤ 2*m := by
  let ζ := cellLaw ν W i
  have hζ : ζ ≤ ν := cellLaw_le ν W i
  have hζfin : IsFiniteMeasure ζ := isFiniteMeasure_of_le _ hζ
  by_cases h : 2*m < ζ.real univ
  · let B := (Subtype.val : Level → ℝ) ⁻¹' Sides.bin W i
    have hIncl : (trimmedCarrier ν W m)ᶜ ∩ B ⊆ (trimmedCore ζ m)ᶜ ∩ B := by
      intro q hq
      exact ⟨fun hC => hq.1 (mem_iUnion.mpr ⟨i,by rw [cellCore,ite_eq_left h]; exact ⟨hq.2,hC⟩⟩),hq.2⟩
    have ht : ζ.real (trimmedCarrier ν W m)ᶜ ≤ ζ.real (trimmedCore ζ m)ᶜ := by
      change (ν.restrict B).real (trimmedCarrier ν W m)ᶜ ≤
        (ν.restrict B).real (Icc (restrictedQuantile ζ m) (restrictedQuantile ζ (ζ.real univ-m)))ᶜ
      rw [measureReal_restrict_apply (trimmedCarrier_measurable _ _ _).compl,
        measureReal_restrict_apply measurableSet_Icc.compl]
      exact measureReal_mono hIncl
    exact ht.trans (trimmedCore_compl_mass hK (hζ.trans hν) hm h.le)
  · exact (measureReal_mono (subset_univ _)).trans (le_of_not_gt h)

end
end SKSharp.UpperFlank
