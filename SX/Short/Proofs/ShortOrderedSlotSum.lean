module
public import SX.Short.Statements.OrderedCurrent
public import UActualClock

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Cavity
open SKSharp.ShortOrderedData
open scoped Classical Topology

private theorem sho_mass (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem sho_integral_split {ν : Measure Level}
    {p : Level} {F : Level → ℝ} (hF : Integrable F ν) (hp : ν {p} = 0) :
    (∫ t, F t ∂ν) = (∫ t in Iio p, F t ∂ν) + (∫ t in Ioi p, F t ∂ν) := by
  have hne : ∀ᵐ t ∂ν, t ≠ p := ae_iff.mpr (by simpa using hp)
  have hInd : (Iio p)ᶜ.indicator F =ᵐ[ν] (Ioi p).indicator F := by
    filter_upwards [hne] with t ht
    have hmem : t ∈ (Iio p)ᶜ ↔ t ∈ Ioi p := by
      change ¬ t < p ↔ p < t
      constructor
      · intro h
        exact lt_of_le_of_ne (not_lt.mp h) ht.symm
      · intro h
        exact not_lt.mpr h.le
    by_cases h : t ∈ Ioi p
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
  have hcomp : (∫ t in (Iio p)ᶜ, F t ∂ν) = ∫ t in Ioi p, F t ∂ν := by
    rw [← integral_indicator measurableSet_Iio.compl, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae hInd
  have hsplit := integral_add_compl (s := Iio p) measurableSet_Iio hF
  rw [hcomp] at hsplit
  exact hsplit.symm

private theorem sho_slots_bound {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hmass : ν.real univ ≤ 1) (F : Times → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (P : Times → Prop) :
    ∀ (xs : List ClockLevel),
    (∀ σ, P σ → ∀ u ∈ xs, ∀ t, P (Function.update σ u t)) →
    (∀ σ, P σ → |F σ| ≤ B) →
    ∀ σ, P σ → |integrateSlots ν F xs σ| ≤ B := by
  intro xs
  induction xs with
  | nil =>
    intro _ hpoint σ hσ
    exact hpoint σ hσ
  | cons u xs ih =>
    intro hstable hpoint σ hσ
    have hst' : ∀ σ, P σ → ∀ v ∈ xs, ∀ t, P (Function.update σ v t) :=
      fun σ hσ v hv t => hstable σ hσ v (List.mem_cons_of_mem _ hv) t
    have hpt : ∀ t, |integrateSlots ν F xs (Function.update σ u t)| ≤ B := fun t =>
      ih hst' hpoint _ (hstable σ hσ u List.mem_cons_self t)
    have h1 : ‖∫ t, integrateSlots ν F xs (Function.update σ u t) ∂ν‖ ≤ B * ν.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all ν fun t => by
        rw [Real.norm_eq_abs]
        exact hpt t)
    rw [Real.norm_eq_abs] at h1
    show |∫ t, integrateSlots ν F xs (Function.update σ u t) ∂ν| ≤ B
    exact h1.trans (mul_le_of_le_one_right hB hmass)

private theorem sho_mrow_regular {s : SKSharp.ShortScope} {n : ℕ}
    (d : ShortOrderedData s n) (m : Mix) (R : Route (Name Label))
    (hR : R ∈ m.panels) (hH : 0 < d.H)
    (hAtom : ∀ q, d.ν {q} = 0) : Regular (d.charge m R) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let G := d.Mtest m
  let A : Labels := if m.aug then {m.i} else {m.i,m.j}
  let P := projectedNames e chosen m.i
  let Grow := if m.aug then augmentedMixedTest d.D G m.p (.inr false) (.inr true) else G
  have hG : ∀ z, ‖G z‖ ≤ 2*d.H := by
    intro z
    change ‖shortTieClip d.D d.H m.q (z ∘ e)‖ ≤ 2*d.H
    rw [Real.norm_eq_abs]
    exact UpperFlank.centeredPairClipAt_bound d.D hH.le m.q
      ((z ∘ e) (some 0, false)) ((z ∘ e) (some 0, true))
  have hGrow : ∀ z, ‖Grow z‖ ≤ 4*d.H := by
    intro z
    dsimp [Grow]
    split
    · exact (augmentedMixedTest_bound d.D G m.p (.inr false) (.inr true)
        (by positivity) hG z).trans_eq (by ring)
    · exact (hG z).trans (by linarith)
  have hrow := mixedRowCharge_admissible d.D d.f.hc d.f.ht.1 Grow
    a b m.i m.j A (by positivity) hGrow
  have hproj := mixedProjectedCharge_admissible d.D d.f.hc d.f.ht.1 G m.p
    a b m.i m.j P (by positivity) hG
  obtain ⟨C,hC,hrowB⟩ := hrow.bdd
  obtain ⟨E,hE,hprojB⟩ := hproj.bdd
  let w := CompactWeights.ofFree d.D.s d.ν
  have hw : w.Bounded _ _ := CompactWeights.ofFree_bounded d.D.s d.ν
  have hweights := ofFree_continuous d.D.s hAtom
  have hMmeas : TreeTestMeasurable (fun _ : Unit => d.Mrow m) := by
    intro S
    change Measurable (fun p : Unit × CompactShape.clocks S =>
      mixedRowCharge d.D d.f.ht.1 Grow a b m.i m.j A (CompactShape.realize S p.2) -
        mixedProjectedCharge d.D d.f.ht.1 G m.p a b m.i m.j P
          (CompactShape.realize S p.2))
    exact ((hrow.meas S).comp measurable_snd).sub ((hproj.meas S).comp measurable_snd)
  have hMb : ∀ V, ‖d.Mrow m V‖ ≤ C+E := by
    intro V
    change ‖mixedRowCharge d.D d.f.ht.1 Grow a b m.i m.j A V -
      mixedProjectedCharge d.D d.f.ht.1 G m.p a b m.i m.j P V‖ ≤ C+E
    exact (norm_sub_le _ _).trans (add_le_add (hrowB V) (hprojB V))
  have hpanel : Regular (R.panel w (d.Mrow m)) :=
    R.regular_panel hw hweights.1.measurable hweights.2.measurable hMmeas
      (add_nonneg hC hE) hMb hR
  obtain ⟨B,hB,hpanelB⟩ := hpanel.bound
  refine ⟨?_, B, hB, fun σ => ?_⟩
  · change Measurable (fun σ =>
      clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree *
        R.panel w (d.Mrow m) σ)
    exact measurable_const.mul hpanel.meas
  · change ‖clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree *
      R.panel w (d.Mrow m) σ‖ ≤ B
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (norm_clockGateProduct_le_one (hardClockGate_range _) _ _) (norm_nonneg _)).trans
        (by simpa using hpanelB σ)

public theorem ShortOrderedSlotSum : SKSharp.ShortOrderedSlotSumStatement := by
  intro s n d k hgood hforecast hfixed hearly hlate m hlocal R hR
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have hAtom : ∀ q, d.ν {q} = 0 := by
    intro q
    have hOρ : hardStart d.x.O.N ≤ d.x.O.ρ := by
      simpa only [d.x.time.1, d.x.time.2.2.1] using d.x.hρ
    exact trialCenterAtomless d.x.O d.D hOρ d.x.penalty q
  have hmass : d.ν.real univ ≤ 1 := sho_mass d.D
  have hkR : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hgood.geom.large
  have hk0 : (0:ℝ) ≤ (k:ℝ) := by linarith
  have hA1 : 1 ≤ d.x.A := by linarith [hgood.geom.high]
  have hA : 0 < d.x.A := by linarith
  have hH : 0 < d.H := by
    have hr : 0 < d.x.r := radius_pos d.D.positiveSize
    change 0 < d.x.r * d.x.A^(1/250:ℝ)
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hv : 0 ≤ d.x.v := by
    have h := d.x.high
    change d.x.A^(-(501/500:ℝ)) ≤ d.x.v at h
    exact (Real.rpow_pos_of_pos hA _).le.trans h
  have hT (q : Level) : 0 ≤ d.T q := (SKSharp.Energy.physicalThermalSquare_mem d.D q).1
  have hL : 0 ≤ d.L := by
    have := Real.log_nonneg hA1
    change 0 ≤ 1 + Real.log d.x.A
    linarith
  have hJ : 0 ≤ d.J k := by
    change 0 ≤ ((k:ℝ)*d.L)^3 / Real.sqrt d.x.M
    exact div_nonneg (pow_nonneg (mul_nonneg hk0 hL) 3) (Real.sqrt_nonneg _)
  have hqp : m.q < m.p := by
    have hp := hlocal.strict.1
    have hpair : List.Pairwise (· < ·) [m.q,m.p] := by
      simpa [jointDomain, List.ofFn_succ] using hp
    exact List.pairwise_pair.mp hpair
  have hvp : d.x.v ≤ cdf d.D m.p :=
    hlocal.rank.trans (Paper.parisiCDF_monotone d.D.profile.val
      (Subtype.coe_le_coe.mpr hqp.le))
  have hreg : Regular (d.charge m R) := sho_mrow_regular d m R hR hH hAtom
  have hfixStable : ∀ (xs : List ClockLevel), (∀ v ∈ xs, v ∈ R.freeSlots) →
      ∀ σ, m.fixed R σ → ∀ v ∈ xs, ∀ t, m.fixed R (Function.update σ v t) := by
    intro xs hxs σ hσ v hv t z hz
    have hne : z ≠ v := by
      intro heq
      apply hz
      rw [heq]
      exact hxs v hv
    simp only [Mix.fixed] at hσ ⊢
    rw [Function.update_of_ne hne]
    exact hσ z hz
  have hstart : m.fixed R m.start := fun _ _ => rfl
  have hbase : 0 ≤ d.H*d.x.v*(d.T m.q+d.T m.p) :=
    mul_nonneg (mul_nonneg hH.le hv) (add_nonneg (hT _) (hT _))
  have hfactor : 0 ≤ d.H*Real.sqrt (d.T m.p)*d.J k :=
    mul_nonneg (mul_nonneg hH.le (Real.sqrt_nonneg _)) hJ
  have hmcap : d.mCap k m.q m.p =
      d.H*d.x.v*(d.T m.q+d.T m.p) + d.H*Real.sqrt (d.T m.p)*d.J k := by
    unfold mCap; ring
  have hk3 : 0 ≤ (k:ℝ)^3 := pow_nonneg hk0 3
  have hU : Unused m.frame.entrance m.frame.tree m.frame.slots := m.frame.unused
  have hnd : R.freeSlots.Nodup := freeSlots_unique hU hR
  by_cases hu : m.slot R ∈ R.freeSlots
  · let F := d.charge m R
    let u := m.slot R
    let E := fun t => Real.sqrt (UpperFlank.earlierSquareEnvelope d.D (d.u k) t)
    let c := (k:ℝ)*d.H*Real.sqrt (d.T m.p)
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg hk0 hH.le) (Real.sqrt_nonneg _)
    have hperm : R.freeSlots.Perm (R.freeSlots.erase u ++ [u]) :=
      (List.perm_cons_erase hu).trans (List.perm_append_singleton u _).symm
    have hinner : ∀ σ, m.fixed R σ →
        |integrateSlots d.ν F [u] σ| ≤ 12*c*d.J k := by
      intro σ hσ
      let f := fun t => F (Function.update σ u t)
      obtain ⟨hFint, g, hgmeas, hgb, hlateBound⟩ := hlate m hlocal R hR hu σ hσ
      have hnorm : d.lateNorm g m.p ≤ 10*d.J k := (hforecast m.p hvp g hgmeas hgb).2.2
      have hlate' : |∫ t in Ioi m.p, f t ∂d.ν| ≤ 11*c*d.J k := by
        calc
          _ ≤ c*(d.J k + d.lateNorm g m.p) := hlateBound
          _ ≤ c*(d.J k+10*d.J k) := mul_le_mul_of_nonneg_left (by linarith) hc
          _ = 11*c*d.J k := by ring
      have hEarlyAE : ∀ᵐ t ∂d.ν.restrict (Iio m.p), |f t| ≤ c*E t :=
        hearly m hlocal R hR hu σ hσ
      have hfiRestr : Integrable f (d.ν.restrict (Iio m.p)) :=
        hFint.mono_measure Measure.restrict_le_self
      have hEintAll : Integrable (fun t => c*E t) d.ν := hgood.tail.earlier.1.const_mul c
      have hEint : Integrable (fun t => c*E t) (d.ν.restrict (Iio m.p)) :=
        hEintAll.mono_measure Measure.restrict_le_self
      have hEarly : |∫ t in Iio m.p, f t ∂d.ν| ≤ c*d.J k := by
        calc
          _ ≤ ∫ t, |f t| ∂d.ν.restrict (Iio m.p) := abs_integral_le_integral_abs
          _ ≤ ∫ t, c*E t ∂d.ν.restrict (Iio m.p) :=
            integral_mono_ae hfiRestr.abs hEint hEarlyAE
          _ ≤ ∫ t, c*E t ∂d.ν := integral_mono_measure Measure.restrict_le_self
            (.of_forall fun t => mul_nonneg hc (Real.sqrt_nonneg _)) hEintAll
          _ = c*(∫ t, E t ∂d.ν) := integral_const_mul _ _
          _ ≤ c*d.J k := mul_le_mul_of_nonneg_left hgood.tail.earlier.2 hc
      have hsplit := sho_integral_split hFint (hAtom m.p)
      show |∫ t, F (Function.update σ u t) ∂d.ν| ≤ 12*c*d.J k
      change |∫ t, f t ∂d.ν| ≤ 12*c*d.J k
      rw [hsplit]
      calc
        _ ≤ |∫ t in Iio m.p, f t ∂d.ν| + |∫ t in Ioi m.p, f t ∂d.ν| := abs_add_le _ _
        _ ≤ c*d.J k + 11*c*d.J k := add_le_add hEarly hlate'
        _ = 12*c*d.J k := by ring
    have hslotEq : d.slotSum m R =
        integrateSlots d.ν (integrateSlots d.ν F [u]) (R.freeSlots.erase u) m.start := by
      change integrateSlots d.ν F R.freeSlots m.start = _
      rw [integrateSlots_perm (ν:=d.ν) hreg hperm hnd m.start, integrateSlots_append]
    have houter := sho_slots_bound hmass
      (integrateSlots d.ν F [u]) (12*c*d.J k)
      (mul_nonneg (mul_nonneg (by norm_num) hc) hJ) (m.fixed R) (R.freeSlots.erase u)
      (hfixStable _ (fun v hv => List.mem_of_mem_erase hv)) hinner m.start hstart
    have hslot : |d.slotSum m R| ≤ 12*c*d.J k := by rw [hslotEq]; exact houter
    have hkbig : 12*(k:ℝ) ≤ (k:ℝ)^3 := by nlinarith [sq_nonneg ((k:ℝ)-12)]
    have hcoeff : 12*c*d.J k ≤ (k:ℝ)^3*(d.H*Real.sqrt (d.T m.p)*d.J k) := by
      calc
        12*c*d.J k = (12*(k:ℝ))*(d.H*Real.sqrt (d.T m.p)*d.J k) := by ring
        _ ≤ (k:ℝ)^3*(d.H*Real.sqrt (d.T m.p)*d.J k) :=
          mul_le_mul_of_nonneg_right hkbig hfactor
    have hthermal : d.H*Real.sqrt (d.T m.p)*d.J k ≤ d.mCap k m.q m.p := by
      rw [hmcap]; linarith
    exact hslot.trans (hcoeff.trans (mul_le_mul_of_nonneg_left hthermal hk3))
  · have hpoint : ∀ σ, m.fixed R σ → |d.charge m R σ| ≤
        (k:ℝ)^2*d.H*d.x.v*(d.T m.q+d.T m.p) :=
      hfixed m hlocal R hR hu
    have hslot := sho_slots_bound hmass (d.charge m R)
      ((k:ℝ)^2*d.H*d.x.v*(d.T m.q+d.T m.p))
      (by
        have : (k:ℝ)^2*d.H*d.x.v*(d.T m.q+d.T m.p) =
            (k:ℝ)^2*(d.H*d.x.v*(d.T m.q+d.T m.p)) := by ring
        rw [this]; exact mul_nonneg (pow_nonneg hk0 2) hbase)
      (m.fixed R) R.freeSlots (hfixStable _ (fun v hv => hv)) hpoint m.start hstart
    have hpow : (k:ℝ)^2 ≤ (k:ℝ)^3 := by nlinarith
    have hsmall : d.H*d.x.v*(d.T m.q+d.T m.p) ≤ d.mCap k m.q m.p := by
      rw [hmcap]; linarith
    calc
      |d.slotSum m R| ≤ (k:ℝ)^2*d.H*d.x.v*(d.T m.q+d.T m.p) := hslot
      _ = (k:ℝ)^2*(d.H*d.x.v*(d.T m.q+d.T m.p)) := by ring
      _ ≤ (k:ℝ)^3*(d.H*d.x.v*(d.T m.q+d.T m.p)) :=
        mul_le_mul_of_nonneg_right hpow hbase
      _ ≤ (k:ℝ)^3*d.mCap k m.q m.p :=
        mul_le_mul_of_nonneg_left hsmall hk3

end SKSharp.Short.Proofs
