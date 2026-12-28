module
public import SX.Mid.Statements.Width

@[expose] public section

open Filter SKUpper

namespace SKSharp
noncomputable section

theorem midComparison_of_parts (moment : MidMomentStatement)
    (inflate : MidInflationStatement) (envelope : MidEnvelopeStatement) :
    MidComparisonStatement := by
  intro β hβ K C hC
  obtain ⟨d, a, t, k, _, hd, ha, ht, hk, _, _, root⟩ := nativeFarInputs.width β hβ
  obtain ⟨R₀, hR₀, pay⟩ := envelope C d a t k hC hd ha ht hk
  refine ⟨d, R₀, hd, hR₀, ?_⟩
  intro R hR D hDB hFive hTrial hBudget
  obtain ⟨hinv, hcdf, _, _, hfloor⟩ := root D (hDB.symm ▸ K) hDB .middle hFive
  obtain ⟨haR, hcost⟩ := pay R hR
  obtain ⟨hb, hs, hw⟩ := hcost _ (upperLogSize_ge_one D.N)
  have hM : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  exact ⟨hBudget.defect.trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hM _)),
    moment D _ a R hTrial hinv hcdf haR,
    (hfloor (Or.inl (by intro he; cases he))).trans hs,
    (inflate D d C hd hC hBudget).trans
      (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg hM _))⟩

theorem midPreparedTrial_of_parts (nativeData : MidNativeStatement)
    (comparison : MidComparisonStatement) : MidPreparedTrialStatement := by
  intro β hβ K
  obtain ⟨Creg, C, hreg, hC, ready⟩ := nativeData β hβ K
  obtain ⟨d, R₀, hd, hR₀, getWidth⟩ := comparison β hβ K C hC
  refine ⟨Creg, C, d, R₀, hreg, hC, hd, hR₀, ?_⟩
  filter_upwards [ready] with n hn
  intro D hN hDB hFive hLate
  have t := hn D hN hDB hFive hLate
  exact ⟨t, fun R hR => getWidth R hR D hDB hFive t.physical.moment t.budget⟩

end
end SKSharp
