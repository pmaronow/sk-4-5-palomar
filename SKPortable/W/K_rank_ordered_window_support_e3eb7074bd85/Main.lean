module
public import SKPortable.Quantiles

@[expose] public section
noncomputable section

open MeasureTheory Set SKPortable

namespace SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85

private theorem restrictedQuantile_monotoneOn (η : Measure RankLevel) :
    MonotoneOn (restrictedQuantile η) (Ioo 0 (η.real univ)) := by
  intro u hu v hv huv
  unfold restrictedQuantile
  apply monotone_projIcc
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro x ⟨hx, _⟩
    exact hx.1
  · refine ⟨1, ?_⟩
    constructor
    · constructor <;> norm_num
    · have hset : {q : RankLevel | (q : ℝ) ≤ (1 : ℝ)} = (univ : Set RankLevel) := by
        ext q
        simp [q.property.2]
      rw [hset]
      exact hv.2.le
  · intro x hx
    exact ⟨hx.1, huv.trans hx.2⟩

end SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85

public theorem SKPortable.W.K_rank_ordered_window_support_e3eb7074bd85.main :
    SKPortable.OrderedRankWindowSupportStatement := by
  intro η a b c d hfinite ha hab hbc hcd hd x hx y hy
  have hbtotal : b < η.real univ := lt_of_le_of_lt hbc (lt_of_lt_of_le hcd hd)
  have hc0 : 0 ≤ c := le_trans ha (le_trans hab.le hbc)
  have hmonoX : MonotoneOn (restrictedQuantile η) (Ioo a b) := by
    intro s hs t ht hst
    apply restrictedQuantile_monotoneOn η
    · exact ⟨lt_of_le_of_lt ha hs.1, lt_trans hs.2 hbtotal⟩
    · exact ⟨lt_of_le_of_lt ha ht.1, lt_trans ht.2 hbtotal⟩
    · exact hst
  have hmonoY : MonotoneOn (restrictedQuantile η) (Ioo c d) := by
    intro s hs t ht hst
    apply restrictedQuantile_monotoneOn η
    · exact ⟨lt_of_le_of_lt hc0 hs.1, lt_of_lt_of_le hs.2 hd⟩
    · exact ⟨lt_of_le_of_lt hc0 ht.1, lt_of_lt_of_le ht.2 hd⟩
    · exact hst
  have hQX : AEMeasurable (restrictedQuantile η) (volume.restrict (Ioo a b)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmonoX
  have hQY : AEMeasurable (restrictedQuantile η) (volume.restrict (Ioo c d)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hmonoY
  have hclXset : MeasurableSet (closure (restrictedQuantile η '' Ioo a b)) :=
    isClosed_closure.measurableSet
  have hclYset : MeasurableSet (closure (restrictedQuantile η '' Ioo c d)) :=
    isClosed_closure.measurableSet
  have hmapX : ∀ᵐ q ∂(rankSlice η a b),
      q ∈ closure (restrictedQuantile η '' Ioo a b) := by
    change ∀ᵐ q ∂((volume.restrict (Ioo a b)).map (restrictedQuantile η)), _
    apply (ae_map_iff hQX hclXset).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact subset_closure ⟨w, hw, rfl⟩
  have hmapY : ∀ᵐ q ∂(rankSlice η c d),
      q ∈ closure (restrictedQuantile η '' Ioo c d) := by
    change ∀ᵐ q ∂((volume.restrict (Ioo c d)).map (restrictedQuantile η)), _
    apply (ae_map_iff hQY hclYset).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact subset_closure ⟨w, hw, rfl⟩
  have hxcl : x ∈ closure (restrictedQuantile η '' Ioo a b) :=
    (Measure.support_subset_of_isClosed isClosed_closure hmapX) hx
  have hycl : y ∈ closure (restrictedQuantile η '' Ioo c d) :=
    (Measure.support_subset_of_isClosed isClosed_closure hmapY) hy
  have hordered : ∀ s ∈ Ioo a b, restrictedQuantile η s ≤ y := by
    intro s hs
    have hsubset : restrictedQuantile η '' Ioo c d ⊆ Ici (restrictedQuantile η s) := by
      rintro q ⟨t, ht, rfl⟩
      apply restrictedQuantile_monotoneOn η
      · exact ⟨lt_of_le_of_lt ha hs.1, lt_trans hs.2 hbtotal⟩
      · exact ⟨lt_of_le_of_lt hc0 ht.1, lt_of_lt_of_le ht.2 hd⟩
      · exact (lt_of_lt_of_le hs.2 (le_trans hbc ht.1.le)).le
    exact (closure_minimal hsubset isClosed_Ici) hycl
  have hsubset : restrictedQuantile η '' Ioo a b ⊆ Iic y := by
    rintro q ⟨s, hs, rfl⟩
    exact hordered s hs
  exact (closure_minimal hsubset isClosed_Iic) hxcl
