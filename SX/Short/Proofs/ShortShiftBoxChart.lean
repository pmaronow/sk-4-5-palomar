module
public import SX.Short.Statements.ShiftWindows

namespace SKSharp.Short.Proofs

open MeasureTheory Filter SKUpper SKSharp.Path

private theorem price_mono (d : ℕ) {a k : ℕ} (hk : a ≤ k) :
    SKSharp.Sides.price d a ≤ SKSharp.Sides.price d k := by
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

public theorem ShortShiftBoxChart : SKSharp.ShortShiftBoxChartStatement := by
  unfold SKSharp.ShortShiftBoxChartStatement SKSharp.ShortThen
  intro Z _ s a
  rw [Filter.eventually_atTop]
  refine ⟨a, fun k hk => Filter.Eventually.of_forall (fun n x _ u _ f w _ hP => ?_)⟩
  obtain ⟨hBoxes, hCoeff⟩ := hP
  have hBoxes' : u.Boxes f w := hBoxes
  have hCoeff' : u.RectCoeff f w a := hCoeff
  show u.BoxCharts f w k
  intro d R hreg e he
  obtain ⟨t, ht, v, hv, htv, hArms, hSlots⟩ := hBoxes' d R hreg e he

  refine ⟨v, hv, t, ht, htv.symm, ?_⟩
  refine SKSharp.Heat.Placement.SlotsAE.mono _ _ hSlots ?_
  intro σ hσ
  obtain ⟨a', b', c', l', hZ⟩ := hσ
  refine ⟨a', b', c', l', ?_⟩
  have hCoeffAE := hCoeff' d R hreg e
  filter_upwards [hZ, hCoeffAE] with z hz hcz
  dsimp only [SKSharp.ShortRun.BoxChart]
  rcases hz with hzero | ⟨S, i, j, hPrefix, hcutI, hcutJ, hopen, hgen⟩
  · exact Or.inl hzero
  · rcases hcutI with ⟨hiEnd, hiBound, hiLt⟩
    rcases hcutJ with ⟨hjEnd, hjBound, hjLt⟩
    obtain ⟨g, hRect, hAgree⟩ := hcz σ t v ht hv htv hArms i b' j l' hiLt hjLt hopen
    have hRectK := hRect.mono_bound (price_mono w.length hk)
    have hClock : Continuous (SKSharp.ShortRun.upperClock f) :=
      SKSharp.Heat.Sites.placementClock_continuous x.D f.hc x.geometry.2.2.1
    have hGmeas : Measurable (Function.uncurry g) := hRectK.measurable hClock
    exact Or.inr ⟨S, i, j, g, hPrefix, hiEnd, hiBound, hiLt.le,
      hjEnd, hjBound, hjLt.le, hRectK, hgen g hGmeas hAgree⟩

end SKSharp.Short.Proofs
