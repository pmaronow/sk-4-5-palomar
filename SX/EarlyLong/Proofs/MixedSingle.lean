module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open scoped Classical
open MeasureTheory

private theorem eVar_const_mul {α : Type*} [LinearOrder α] (c : ℝ) (f : α → ℝ) (t : Set α) :
    eVariationOn (fun x => c * f x) t ≤ ENNReal.ofReal |c| * eVariationOn f t := by
  have h : ∀ p : ℕ × {u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ t},
      ∑ i ∈ Finset.range p.1, edist (c * f (p.2.1 (i + 1))) (c * f (p.2.1 i)) ≤
        ENNReal.ofReal |c| * eVariationOn f t := by
    intro p
    calc ∑ i ∈ Finset.range p.1, edist (c * f (p.2.1 (i + 1))) (c * f (p.2.1 i))
        = ENNReal.ofReal |c| *
            ∑ i ∈ Finset.range p.1, edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
            ENNReal.ofReal_mul (abs_nonneg c)]
      _ ≤ ENNReal.ofReal |c| * eVariationOn f t := by
          gcongr
          exact eVariationOn.sum_le p.2.2.1 p.2.2.2
  exact iSup_le h

private theorem assign_off (r : SKSharp.EL.MixRoute)
    (σ : SKSharp.Heat.Placement.Times) (t : SKUpper.Level)
    (ht : t ≠ r.pivot) (hb : t ≠ r.birth) (z p : SKUpper.Level) :
    r.assign (Function.update σ r.birth z) p t = r.assign σ 0 t := by
  unfold SKSharp.EL.MixRoute.assign
  by_cases h : t ∈ ({0, r.pivot, 1} : Finset SKUpper.Level)
  · rw [SKSharp.Heat.Placement.patchTimes_of_mem _ _ _ h,
      SKSharp.Heat.Placement.patchTimes_of_mem _ _ _ h]
    simp [ht]
  · rw [SKSharp.Heat.Placement.patchTimes_of_nmem _ _ _ h,
      SKSharp.Heat.Placement.patchTimes_of_nmem _ _ _ h]
    simp [hb]

private theorem cut_choice (r : SKSharp.EL.MixRoute) (hr : r.Valid)
    (σ : SKSharp.Heat.Placement.Times) (u : Option SKUpper.Level) :
    ∃ w : SKSharp.EL.Cut, ∀ p z : SKUpper.Level,
      u.map (r.assign (Function.update σ r.birth z) p) = w.time p z := by
  cases u with
  | none => exact ⟨.fixed none, fun p z => rfl⟩
  | some t =>
    by_cases ht : t = r.pivot
    · subst ht
      refine ⟨.pivot, fun p z => ?_⟩
      simp only [Option.map_some, SKSharp.EL.Cut.time]
      rw [hr.stamp]
    · by_cases hb : t = r.birth
      · subst hb
        refine ⟨.fresh, fun p z => ?_⟩
        simp only [Option.map_some, SKSharp.EL.Cut.time]
        rw [hr.slot, Function.update_self]
      · refine ⟨.fixed (some (r.assign σ 0 t)), fun p z => ?_⟩
        simp only [Option.map_some, SKSharp.EL.Cut.time]
        rw [assign_off r σ t ht hb z p]

public theorem MixedSingle : SKSharp.EL.MixedSingleStatement := by
  intro s r hr u hphys σ A hA hmeas hbv
  have hApos : 0 < A := lt_of_lt_of_le one_pos hA
  have hAne : A ≠ 0 := hApos.ne'
  obtain ⟨w, hw⟩ := cut_choice r hr σ u
  refine ⟨w, fun p z => A⁻¹ * r.slice s σ p z, ?_, ?_, ?_⟩
  · show Measurable (fun x : SKUpper.Level × SKUpper.Level => A⁻¹ * r.slice s σ x.1 x.2)
    exact hmeas.const_mul A⁻¹
  · intro p
    have hp := hbv p
    unfold SKSharp.EL.weightBV at hp ⊢
    obtain ⟨hm, hb, hv⟩ := hp
    refine ⟨hm.const_mul A⁻¹, fun z => ?_, ?_⟩
    · show |A⁻¹ * r.slice s σ p z| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hApos)]
      calc A⁻¹ * |r.slice s σ p z| ≤ A⁻¹ * A :=
            mul_le_mul_of_nonneg_left (hb z) (inv_nonneg.2 hApos.le)
        _ = 1 := inv_mul_cancel₀ hAne
    · calc eVariationOn (fun z => A⁻¹ * r.slice s σ p z) Set.univ
          ≤ ENNReal.ofReal |A⁻¹| * eVariationOn (r.slice s σ p) Set.univ :=
            eVar_const_mul A⁻¹ (r.slice s σ p) Set.univ
        _ ≤ ENNReal.ofReal |A⁻¹| * ENNReal.ofReal A := by gcongr
        _ = ENNReal.ofReal (|A⁻¹| * A) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
        _ = ENNReal.ofReal 1 := by rw [abs_of_pos (inv_pos.2 hApos), inv_mul_cancel₀ hAne]
  · intro p
    simp only [SKSharp.EL.mixedInner, SKSharp.Heat.Placement.integrateSlots]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [← hw p z]
    have hpanel : r.panel s p (Function.update σ r.birth z) =
        r.coeff s (Function.update σ r.birth z) p * r.phys s (Function.update σ r.birth z) p :=
      rfl
    have hsl : r.slice s σ p z = r.coeff s (Function.update σ r.birth z) p := rfl
    rw [hpanel, hsl]
    by_cases hc : r.cell (Function.update σ r.birth z) p
    · rw [hphys _ _ hc, Function.update_self]
      simp [mul_assoc, mul_inv_cancel_left₀ hAne]
    · simp [SKSharp.EL.MixRoute.coeff, hc]

end SKSharp.EarlyLong.Proofs
