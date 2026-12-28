module
public import SX.Long.Statements.ExteriorMotion
public import UQExteriorPanel
public import HeatCombPrefix
public import HeatCubicAssignment
public import HeatCubicPanelMotion
public import HeatCubicRunActual

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Long.Exterior
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement

private lemma slots_bound_of_mass (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (F : Times → ℝ) (C : ℝ) (hC : 0 ≤ C) (hF : ∀ σ, |F σ| ≤ C) :
    ∀ (l : List ClockLevel) (σ : Times), |integrateSlots ν F l σ| ≤ C := by
  intro l
  induction l with
  | nil => intro σ; exact hF σ
  | cons u us ih =>
    intro σ
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun r => integrateSlots ν F us (Function.update σ u r)) (C := C)
      (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact ih _)
    rw [Real.norm_eq_abs] at h
    show |∫ r, integrateSlots ν F us (Function.update σ u r) ∂ν| ≤ C
    calc _ ≤ C * ν.real univ := h
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hm hC
      _ = C := mul_one C

public theorem ExteriorPrescribedCharge : SKSharp.Long.Exterior.PrescribedChargeStatement := by
  intro d t hd hprior w hw hgain hint
  unfold Prescribed Earlier at hw
  obtain ⟨S, k, T, hfr, r, s, x, y, hrs, hxo, hyo, hcond⟩ := hw
  obtain ⟨hx, hy⟩ := hcond
  unfold Framed at hfr
  have hr : w.r ∈ routes 0 w.f.slots w.f.base := (List.mem_filter.mp w.mem).1
  obtain ⟨hMpos, hvpos, hHpos, hupos, hΔpos, hpadpos⟩ := hd.scale.pos
  have ht8 : (8:ℝ) ≤ t := by
    have := hd.scale.large
    norm_num at this
    linarith
  have hN : 2 ≤ d.D.N := by
    have := d.hm
    rw [d.size]
    omega
  have hsfl : 0 < d.D.s := d.D.floorRange.1
  have hMne : d.M ≠ 0 := hMpos.ne'
  have hvne : d.v ≠ 0 := hvpos.ne'
  have hfin : IsFiniteMeasure (freeMeasure d.D) :=
    ⟨by rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ]; exact ENNReal.ofReal_lt_top⟩
  have hmass : (freeMeasure d.D).real univ ≤ 1 := by
    rw [measureReal_def, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 - d.D.s by linarith [d.D.floorRange.2])]
    linarith [d.D.floorRange.1]
  have hL0 : (0:ℝ) ≤ 2 * d.H := by linarith
  have hK : (0:ℝ) ≤ t^2 * d.v := mul_nonneg (sq_nonneg _) hvpos.le

  have hbd : ∀ z, Good d z → ∀ σ0 : Times,
      |pairMovement d.D d.ht.1 d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
        (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0)|
        ≤ 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 := by
    intro z hz σ0
    have hT0 : 0 ≤ physicalThermalSquare d.D z.2 := by
      unfold physicalThermalSquare
      exact integral_nonneg fun _ => sq_nonneg _
    have hC0 : 0 ≤ 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hvpos.le) hHpos.le) hT0
    have hfix : ∀ q ∈ w.f.base.forkNodes,
        rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0 q = w.f.clocks (bottom w.l z) q := by
      intro q hq
      unfold rootPanelAt panelAt
      exact patchTimes_of_mem _ _ _ hq
    have hpivot : w.f.pivot ∈ w.f.base.forkNodes := history_pivot
    have hold : w.f.old ∈ w.f.base.forkNodes :=
      (comb_forks w.f.old).mpr (Or.inl (by simp [SKSharp.Long.Exterior.history]))
    have hne : w.f.pivot ≠ w.f.old := by
      intro e
      have hnd := List.nodup_cons.mp w.f.comb.unique
      apply hnd.1
      rw [e]
      simp [SKSharp.Long.Exterior.history]
    have hpiv_val : rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0 w.f.pivot = w.l z := by
      rw [hfix _ hpivot]
      simp [Panel.clocks, bottom]
    have hold_val : rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0 w.f.old = z.2 := by
      rw [hfix _ hold]
      simp [Panel.clocks, bottom, hne.symm]
    have hpp : rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0 w.f.pivot ≤ z.1 := by
      rw [hpiv_val]
      exact (w.lower.2 z hz.1).2
    have hSide : SideTest d.D
        (S.retimeClocks (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0))
        (oldClip d z) :=
      PriorTest.side (D := d.D) ((hprior z).1)
        (w.f.comb.exterior d.D hfr ((hprior z).1) (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0))
    by_cases hb : StrictAt 0 (w.r.tree.retimeClocks (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0)) ∧
        StrictAt 0 (w.r.tree.retimeClocks (Function.update (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0) w.f.pivot z.1))
    · have hBound := hgain z hz σ0 hb.2
      have hth := pairMovement_exterior_thermal_price d.D hN d.ht.1 d.Q a b hfr hpivot
        (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0) hpp (oldClip d z) hSide hL0
        (fun v => (hprior z).2.1 v) hrs hxo hyo hK hBound
      rw [hx, hy, hold_val] at hth
      have hsq := Real.mul_self_sqrt hT0
      have hfinal : 4 * (t^2 * d.v) * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2)
          * Real.sqrt (physicalThermalSquare d.D z.2) = 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 := by
        calc 4 * (t^2 * d.v) * (2 * d.H) * Real.sqrt (physicalThermalSquare d.D z.2)
              * Real.sqrt (physicalThermalSquare d.D z.2)
            = 8 * t^2 * d.v * d.H * (Real.sqrt (physicalThermalSquare d.D z.2)
              * Real.sqrt (physicalThermalSquare d.D z.2)) := by ring
          _ = 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 := by rw [hsq]
      exact hth.trans (le_of_eq hfinal)
    · have h0 : pairMovement d.D d.ht.1 d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
          (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0) = 0 := by
        unfold pairMovement
        dsimp only
        simp [hb]
      rw [h0, abs_zero]
      exact hC0

  have hshift : ∀ z, Good d z → |w.shift d z| ≤ 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 := by
    intro z hz
    have hC0 : 0 ≤ 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 := by
      have hT0 : 0 ≤ physicalThermalSquare d.D z.2 := by
        unfold physicalThermalSquare
        exact integral_nonneg fun _ => sq_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hvpos.le) hHpos.le) hT0
    have hl : ∀ q ∈ w.r.freeSlots, q ∉ insert 0 w.f.base.forkNodes ∧ q ≠ 1 := by
      intro q hq
      exact ⟨freeSlots_disjoint w.f.comb.fresh hr hq, fun e => w.f.comb.route_top hr (e ▸ hq)⟩
    have e := integrateSlots_rootPanelAt (freeMeasure d.D)
      (pairMovement d.D d.ht.1 d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1)
      0 w.f.base w.r.freeSlots hl (w.f.clocks (bottom w.l z)) id
    have hs : w.shift d z = integrateSlots (freeMeasure d.D)
        (fun σ0 => pairMovement d.D d.ht.1 d.Q a b (oldClip d z) w.r w.f.i w.f.j w.f.pivot z.1
          (rootPanelAt 0 w.f.base (w.f.clocks (bottom w.l z)) σ0)) w.r.freeSlots id := by
      rw [e]
      rfl
    rw [hs]
    exact slots_bound_of_mass (freeMeasure d.D) hmass _ _ hC0 (fun σ0 => hbd z hz σ0) _ _

  have hae : ∀ᵐ z ∂d.π, |w.shift d z| ≤ 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 :=
    hd.support.good.mono fun z hz => hshift z hz
  have hold := hd.thermal.old
  dsimp only at hold
  obtain ⟨hTint, hTbound, -, -⟩ := hold
  have hC' : 0 ≤ 8 * t^2 * d.v * d.H := by positivity
  have hmono : ∫ z, |w.shift d z| ∂d.π ≤ ∫ z, 8 * t^2 * d.v * d.H * physicalThermalSquare d.D z.2 ∂d.π :=
    integral_mono_ae hint.abs (hTint.const_mul _) hae
  rw [integral_const_mul] at hmono
  have hcost : d.H / d.M ≤ cost d := by
    unfold cost
    have h1 : 0 ≤ d.H^2 * paddedDefect d.D := mul_nonneg (sq_nonneg _) hpadpos
    have h2 : 0 ≤ d.H^2 / (d.M * d.D.s) := div_nonneg (sq_nonneg _) (mul_nonneg hMpos.le hsfl.le)
    have h3 : 0 ≤ d.H / (d.M * d.v) * (d.v + d.Δ + uScale d + Real.sqrt (d.H / uScale d)) := by
      have := Real.sqrt_nonneg (d.H / uScale d)
      exact mul_nonneg (div_nonneg hHpos.le (mul_nonneg hMpos.le hvpos.le)) (by linarith)
    linarith
  have hHM : 0 ≤ d.H / d.M := div_nonneg hHpos.le hMpos.le
  have h8 : 8 * t^3 ≤ t^4 := by
    have h3 : (0:ℝ) ≤ t^3 := by positivity
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr ht8)]
  have ht4 : (0:ℝ) ≤ t^4 := by positivity
  unfold Charge Paid
  refine ⟨hint, ?_⟩
  calc ∫ z, |w.shift d z| ∂d.π
      ≤ 8 * t^2 * d.v * d.H * ∫ z, physicalThermalSquare d.D z.2 ∂d.π := hmono
    _ ≤ 8 * t^2 * d.v * d.H * (t / (d.M * d.v)) :=
        mul_le_mul_of_nonneg_left hTbound hC'
    _ = 8 * t^3 * (d.H / d.M) := by
        field_simp
    _ ≤ t^4 * (d.H / d.M) := mul_le_mul_of_nonneg_right h8 hHM
    _ ≤ t^4 * cost d := mul_le_mul_of_nonneg_left hcost ht4

end SKSharp.Long.Proofs
