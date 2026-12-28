module
public import KScalarNativeWeights

@[expose] public section

open MeasureTheory Set Paper

namespace SKSharp.Scalar
noncomputable section

theorem nativeScalarWeights_left_add_atom (μ : Paper.ParisiMeasure) (s : ℝ) (q : Paper.Overlap) :
    (nativeScalarWeights μ s).left q+(μ:Measure Paper.Overlap).real {q} = parisiCDF μ q := by
  let ν := (μ : Measure Paper.Overlap)
  have hs : Iio q ∪ {q} = Iic q := Set.ext fun x => by
    change x < q ∨ x = q ↔ x ≤ q
    exact ⟨fun h => h.elim le_of_lt le_of_eq,lt_or_eq_of_le⟩
  have hd : Disjoint (Iio q) ({q} : Set Paper.Overlap) := by
    rw [disjoint_left]
    intro x hx hy
    change x = q at hy
    exact (ne_of_lt (show x < q from hx)) hy
  change ν.real (Iio q)+ν.real {q} = ν.real (Iic q)
  rw [←measureReal_union hd (measurableSet_singleton q),hs]

theorem scalar_setIntegral_Ioc_split_end (ν : Measure Paper.Overlap) [IsFiniteMeasure ν]
    (a c : Paper.Overlap) (hac : a < c) (F : Paper.Overlap → ℝ) (hF : Integrable F ν) :
    (∫ r in Ioc a c, F r ∂ν) = (∫ r in Ioo a c, F r ∂ν)+ν.real {c}*F c := by
  have hs : Ioo a c ∪ {c} = Ioc a c := Set.ext fun x => by
    change (a < x ∧ x < c) ∨ x = c ↔ a < x ∧ x ≤ c
    constructor
    · rintro (h|rfl)
      · exact ⟨h.1,h.2.le⟩
      · exact ⟨hac,le_rfl⟩
    · intro h
      exact (lt_or_eq_of_le h.2).elim (fun hx => Or.inl ⟨h.1,hx⟩) Or.inr
  have hd : Disjoint (Ioo a c) ({c} : Set Paper.Overlap) := by
    rw [disjoint_left]
    intro x hx hy
    change x = c at hy
    exact (ne_of_lt hx.2) hy
  rw [←hs,setIntegral_union hd (measurableSet_singleton c) hF.integrableOn hF.integrableOn,integral_singleton,smul_eq_mul]

end
end SKSharp.Scalar
