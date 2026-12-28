module
public import Profiles

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup

namespace SKSharp.LowerDensity
noncomputable section

theorem signed_support_top {β : ℝ} {J : Core β} {n : ℕ} {l : Fin n → ℝ}
    {D : Trial} {B M L δ R : ℝ} (d : Design D J l B M L δ R)
    {v : Fin n → Bool} (hv : Formula D.profile (J.spreadCDF D.s R) l L δ v) :
    freeSupport D ⊆ {q : Level | (q:ℝ) ≤ J.q} := by
  have hq : Paper.parisiCDF D.profile.val J.q = 1 := by
    rw [hv _ (Ioo_subset_Icc_self J.top),J.spreadAt (floorBound D).2 d.spread le_rfl,
      d.tiling.off v (fun h => J.interior.not_gt h.2),add_zero]
  have he : freeMeasure D ≤ (D.profile.val : Measure Level) := by
    rw [← root_add_parisiFreeMeasure _ _ (floorBound D) D.profile.property]
    exact Measure.le_add_left le_rfl
  let T := {q : Level | (q:ℝ) ≤ J.q}
  have hT : IsClosed T := isClosed_le continuous_subtype_val continuous_const
  have ht : T ∈ ae (D.profile.val : Measure Level) := by
    change (D.profile.val : Measure Level) Tᶜ = 0
    have hh : (D.profile.val : Measure Level) T = 1 := by
      simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] using
        congrArg ENNReal.ofReal (show ((D.profile.val : Measure Level) T).toReal = 1 from hq)
    rw [measure_compl hT.measurableSet (measure_ne_top _ _),measure_univ,hh,tsub_self]
  exact (Measure.support_mono he).trans (Measure.support_subset_of_isClosed hT ht)

end
end SKSharp.LowerDensity
