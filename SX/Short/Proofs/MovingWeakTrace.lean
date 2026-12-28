module
public import SX.Short.Statements.MovingKernel
import UNearMaskReceipts
import UShortClip
import HeatTrialExpansion
import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

noncomputable section

open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c
  (P_prob w_nonneg w_sum abs_wsum_le mc c_abs mG ov_S_sq thermal_eq)

private theorem wt_mean_continuous (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem wt_self_continuous (D : Trial) (ω : Sample D) :
    Continuous (fun q => selfOverlap D q ω) :=
  ((continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D) (oldTimeBound D)
    ω.1).norm.pow 2).div_const _

private theorem wt_weight_continuous (D : Trial) (hρ : 0 < D.ρ) (ω : Sample D)
    (σ : Configuration D.N) : Continuous (fun q => jointSpinWeight D q ω σ) :=
  shiftedRestartSpinContinuity_of_deps D hρ ω.1 σ

private theorem wt_thermal_continuous (D : Trial) (hρ : 0 < D.ρ) :
    Continuous (physicalThermalSquare D) := by
  let _ := P_prob D
  rw [funext (thermal_eq D)]
  refine continuous_of_dominated (bound := fun _ => (4 : ℝ)) ?_ ?_ (integrable_const 4) ?_
  · intro q
    exact ((mG D SKSharp.UpperFlank.jointSpinVersion hρ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact fun q => .of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_wsum_le _ (w_nonneg D q ω) (w_sum D q ω) _ _ (ov_S_sq D q ω)
  · refine .of_forall fun ω => continuous_finsetSum _ fun σ _ =>
      continuous_finsetSum _ fun τ _ => ?_
    exact ((wt_weight_continuous D hρ ω σ).mul (wt_weight_continuous D hρ ω τ)).mul
      ((continuous_const.sub (wt_self_continuous D ω)).pow 2)

private theorem wt_centered_continuous (D : Trial) (ω : Sample D) :
    Continuous (fun q => centeredSelf D q ω) :=
  (wt_self_continuous D ω).sub (wt_mean_continuous D)

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.Spine Scalar Cavity UpperFlank BudgetScale

private theorem wt_dom_le {D : Trial} {j : ℕ} {u : Fin j → Level} {t : Level}
    (h : (u,t) ∈ jointDomain D j (· ≤ ·)) :
    (∀ i i' : Fin j, i < i' → u i ≤ u i') ∧ (∀ i, u i ≤ t) ∧
      (∀ i, u i ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧ t ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
  obtain ⟨hp, hm⟩ := h
  rw [List.pairwise_append, List.pairwise_ofFn] at hp
  refine ⟨hp.1, fun i => hp.2.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩) _ (List.mem_singleton_self _),
    fun i => hm _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)),
    hm _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

private theorem wt_dom_lt {D : Trial} {j : ℕ} {u : Fin j → Level} {t : Level}
    (h : (u,t) ∈ jointDomain D j (· < ·)) :
    (∀ i i' : Fin j, i < i' → u i < u i') ∧ (∀ i, u i ∈ Ioo (0:Level) 1 ∩ freeSupport D) := by
  obtain ⟨hp, hm⟩ := h
  rw [List.pairwise_append, List.pairwise_ofFn] at hp
  exact ⟨hp.1, fun i => hm _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩))⟩

private theorem wt_dom_mk {D : Trial} {j : ℕ} {u : Fin j → Level} {t : Level}
    (h1 : ∀ i i' : Fin j, i < i' → u i ≤ u i') (h2 : ∀ i, u i ≤ t)
    (h3 : ∀ i, u i ∈ Ioo (0:Level) 1 ∩ freeSupport D) (h4 : t ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    (u,t) ∈ jointDomain D j (· ≤ ·) := by
  refine ⟨?_, ?_⟩
  · show (List.ofFn u ++ [t]).Pairwise (· ≤ ·)
    rw [List.pairwise_append, List.pairwise_ofFn]
    refine ⟨h1, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    rw [List.mem_singleton.1 hb]
    exact h2 i
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact h3 i
    · rw [List.mem_singleton.1 hp]
      exact h4

private theorem wt_cont_mk {D : Trial} {n : ℕ} {u : Fin (n+1) → Level} {q : Level}
    (h1 : ∀ i i' : Fin (n+1), i < i' → u i ≤ u i')
    (h3 : ∀ i, u i ∈ Ioo (0:Level) 1 ∩ freeSupport D) (h4 : u (Fin.last n) ≤ q) (h5 : q < 1) :
    (u,q) ∈ jointContinuation D n (· ≤ ·) := by
  refine ⟨List.pairwise_ofFn.2 h1, ?_, h4, h5⟩
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
  exact h3 i

private theorem wt_seq_lim {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    {S : Set X} {p : X} {a : ℕ → X} (hg : ContinuousOn g S) (hp : p ∈ S)
    (ha : Tendsto a atTop (𝓝 p)) (haS : ∀ᶠ m in atTop, a m ∈ S) :
    Tendsto (fun m => g (a m)) atTop (𝓝 (g p)) :=
  (hg p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ha, haS⟩)

private theorem wt_law_prob (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  have := P_prob D
  unfold Path.law
  infer_instance

private theorem wt_cs_meas (D : Trial) (y : Level) :
    Measurable (fun ω : Path.Point D => centeredSelf D y ω) := by
  have hs : Measurable (fun z : Path.Point D => (show Sample D from z)) :=
    fun _ h => h.nullMeasurableSet
  exact ((mc D).comp (measurable_const.prodMk measurable_id)).comp hs

private def wtPair (D : Trial) {j : ℕ} (u : Fin j → Level) (G : JointTest j D.N) (y : Level) : ℝ :=
  ∫ ω, jointSideAverage D (u,y) G ω * centeredSelf D y ω ∂Path.law D

private theorem wt_side_bound (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Path.Point D) : |jointSideAverage D x G ω| ≤ ∑ w, |G w| := by
  have hP : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
    (Heat.Spine.trialSideKernel_markov D _).isProbabilityMeasure ω
  unfold jointSideAverage
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ∑ w, |G w|) (.of_forall fun y => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun w => |G w|) (fun w _ => abs_nonneg _)
    (Finset.mem_univ _)

private theorem wt_pair_bound (D : Trial) {j : ℕ} (u : Fin j → Level) (G : JointTest j D.N)
    (y : Level) : |wtPair D u G y| ≤ ∑ w, |G w| := by
  have := wt_law_prob D
  have h := norm_integral_le_of_norm_le_const (μ := Path.law D) (C := ∑ w, |G w|)
    (f := fun ω => jointSideAverage D (u,y) G ω * centeredSelf D y ω)
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (wt_side_bound D (u,y) G ω) (c_abs D y ω) (abs_nonneg _)
        ((abs_nonneg _).trans (wt_side_bound D (u,y) G ω))).trans_eq (mul_one _))
  simpa [Real.norm_eq_abs, wtPair] using h

private theorem wt_pair_cont (D : Trial) {j : ℕ} (u : Fin j → Level) (G : JointTest j D.N)
    (t0 : Level) (hi : Integrable (jointSideAverage D (u,t0) G) (Path.law D)) :
    Continuous (wtPair D u G) := by
  have := wt_law_prob D
  show Continuous fun y => ∫ ω, jointSideAverage D (u,t0) G ω * centeredSelf D y ω ∂Path.law D
  refine continuous_of_dominated (bound := fun ω => ‖jointSideAverage D (u,t0) G ω‖) ?_ ?_
    hi.norm ?_
  · intro y
    exact hi.aestronglyMeasurable.mul (wt_cs_meas D y).aestronglyMeasurable
  · intro y
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (c_abs D y ω))
  · exact .of_forall fun ω => continuous_const.mul (wt_centered_continuous D ω)

private theorem wt_atom (D : Trial) (hc : WeakClock D) (mass : VarianceClockMassTransport D)
    (t : Level) : freeMeasure D {t} = 0 := by
  have hvc := (Heat.CompactRow.trialVarianceClock_properties D hc).1
  have h0 := mass.2.2.2.2.2.1 (varianceMap D t)
  unfold imageFreeMeasure at h0
  rw [Measure.map_apply hvc.measurable (measurableSet_singleton _)] at h0
  exact measure_mono_null (fun y hy => by
    rw [mem_singleton_iff.1 hy]; rfl) h0

private theorem wt_main {s : ShortScope} {n0 : ℕ} {x : ShortCase s n0} {f : ShortFrame x}
    {n : ℕ} (d : MovingProbe f (n+1)) (k : ℕ) (hR : SpineReadoutStatement)
    (hO : OrderedTraceStatement)
    (hS : ∀ d' : MovingProbe f (n+1), d'.strict → d'.smoothAt k) : d.smoothAt k := by
  intro q hq
  rcases eq_or_lt_of_le hq.1 with hqt | hqt
  · rw [← hqt]
    simp [MovingProbe.jump, MovingProbe.span]
  have mass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hN : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  obtain ⟨hcl, hcont, -⟩ := hO x.D f.m f.hm f.size f.ht f.hc mass (n+1) 3 (Finset.range 4)
    le_rfl (by simp)
  obtain ⟨hmono, hle, hmem, htmem⟩ := wt_dom_le d.chart
  have hlast : d.v (Fin.last n) = d.t := by
    obtain ⟨i, hi⟩ := d.last
    refine le_antisymm (hle _) (hi ▸ ?_)
    rcases eq_or_lt_of_le (Fin.le_last i) with h | h
    · rw [h]
    · exact hmono _ _ h
  obtain ⟨a, haU, ha⟩ := mem_closure_iff_seq_limit.1 (hcl d.chart)
  let vm : ℕ → Fin (n+1) → Level := fun m => (a m).1
  let tm : ℕ → Level := fun m => vm m (Fin.last n)
  have hU : ∀ m, (∀ i i' : Fin (n+1), i < i' → vm m i < vm m i') ∧
      (∀ i, vm m i ∈ Ioo (0:Level) 1 ∩ freeSupport x.D) := fun m => wt_dom_lt (haU m)
  have hmonom : ∀ m, ∀ i i' : Fin (n+1), i < i' → vm m i ≤ vm m i' :=
    fun m i i' h => ((hU m).1 i i' h).le
  have vle : ∀ m i, vm m i ≤ tm m := by
    intro m i
    rcases eq_or_lt_of_le (Fin.le_last i) with h | h
    · rw [h]
    · exact hmonom m _ _ h
  have hvm : Tendsto vm atTop (𝓝 d.v) := (continuous_fst.tendsto _).comp ha
  have htm : Tendsto tm atTop (𝓝 d.t) := by
    have := ((continuous_apply (Fin.last n)).tendsto d.v).comp hvm
    rwa [hlast] at this
  have hchart : ∀ m, (vm m, tm m) ∈ jointDomain x.D (n+1) (· ≤ ·) := fun m =>
    wt_dom_mk (hmonom m) (vle m) (hU m).2 ((hU m).2 _)
  let dm : ℕ → MovingProbe f (n+1) := fun m =>
    { v := vm m, t := tm m, chart := hchart m, last := ⟨Fin.last n, rfl⟩, G := d.G,
      ignores := d.ignores }
  have hstrict : ∀ m, (dm m).strict := fun m => List.pairwise_ofFn.2 (hU m).1
  have hevq : ∀ᶠ m in atTop, tm m < q := htm.eventually (gt_mem_nhds hqt)

  obtain ⟨CK, hCK, w, hw, hw1, hwK⟩ := Scalar.trialKernelJumpWeight_normalized x.D f.hc (blend x.D)
  let K := trialKernelJumpWeight x.D (blend x.D)
  have hKb : ∀ y, |K y| ≤ CK := by
    intro y
    show |trialKernelJumpWeight x.D (blend x.D) y| ≤ CK
    rw [← hwK, abs_mul, abs_of_pos hCK]
    exact mul_le_of_le_one_right hCK.le (hw1 y)
  have hKm : Measurable K := by
    have : K = fun y => CK * w y := funext fun y => (hwK y).symm
    rw [this]
    exact hw.const_mul _
  let G := d.G
  let B := ∑ w, |G w|

  have readout : ∀ (u : Fin (n+1) → Level) (y : Level), (u,y) ∈ jointDomain x.D (n+1) (· ≤ ·) →
      wtPair x.D u G y = jointExpect x.D f.ht.1 (jointTree (u,y))
          (timesOverlap G (none,false) (none,true)) -
        expectedSelfOverlap x.D y * jointExpect x.D f.ht.1 (jointTree (u,y)) G := by
    intro u y hy
    exact ((hR x.D f.ht hN f.hc mass (n+1) (u,y) hy G d.ignores).2.2).symm
  have hint : ∀ (u : Fin (n+1) → Level) (y : Level), (u,y) ∈ jointDomain x.D (n+1) (· ≤ ·) →
      Integrable (jointSideAverage x.D (u,y) G) (Path.law x.D) := fun u y hy =>
    (hR x.D f.ht hN f.hc mass (n+1) (u,y) hy G d.ignores).1
  have prc : ∀ m, Continuous (wtPair x.D (vm m) G) := fun m =>
    wt_pair_cont x.D (vm m) G (tm m) (hint _ _ (hchart m))

  have hfin : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
  have hsupp : ∀ᵐ y ∂freeMeasure x.D, y ∈ freeSupport x.D := Measure.support_mem_ae
  have hne : ∀ᵐ y ∂freeMeasure x.D, y ∈ ({d.t} : Set Level)ᶜ :=
    compl_mem_ae_iff.2 (wt_atom x.D f.hc mass d.t)
  have hdct : Tendsto (fun m => ∫ y, (Ioo (tm m) q).indicator
        (fun y => K y * wtPair x.D (vm m) G y) y ∂freeMeasure x.D) atTop
      (𝓝 (∫ y, (Ioo d.t q).indicator (fun y => K y * wtPair x.D d.v G y) y ∂freeMeasure x.D)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => CK * B) (fun m => ?_)
      (integrable_const _) (fun m => ?_) ?_
    · exact ((hKm.mul (prc m).measurable).indicator measurableSet_Ioo).aestronglyMeasurable
    · refine .of_forall fun y => (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb y) (wt_pair_bound _ _ _ y) (abs_nonneg _) hCK.le
    · filter_upwards [hsupp, hne] with y hy hyt
      have hyt' : y ≠ d.t := hyt
      rcases lt_or_gt_of_ne hyt' with hy1 | hy1
      · have hev : ∀ᶠ m in atTop, y < tm m := htm.eventually (lt_mem_nhds hy1)
        rw [indicator_of_notMem (fun h => lt_asymm hy1 h.1)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with m hm
        rw [indicator_of_notMem (fun h => lt_asymm hm h.1)]
      · by_cases hyq : y < q
        · have hev : ∀ᶠ m in atTop, tm m < y := htm.eventually (gt_mem_nhds hy1)
          rw [indicator_of_mem (show y ∈ Ioo d.t q from ⟨hy1, hyq⟩)]
          have hyS : y ∈ Ioo (0:Level) 1 ∩ freeSupport x.D :=
            ⟨⟨htmem.1.1.trans hy1, hyq.trans hq.2⟩, hy⟩
          have hvV : (d.v,y) ∈ jointDomain x.D (n+1) (· ≤ ·) :=
            wt_dom_mk hmono (fun i => (hle i).trans hy1.le) hmem hyS
          have hmV : ∀ᶠ m in atTop, (vm m, y) ∈ jointDomain x.D (n+1) (· ≤ ·) :=
            hev.mono fun m hm => wt_dom_mk (hmonom m) (fun i => (vle m i).trans hm.le) (hU m).2 hyS
          have hT : Tendsto (fun m => (vm m, y)) atTop (𝓝 (d.v, y)) :=
            hvm.prodMk_nhds tendsto_const_nhds
          have hX := wt_seq_lim hcont
            (Set.mk_mem_prod hvV (mem_univ (timesOverlap G (none,false) (none,true))))
            (a := fun m => ((vm m, y), timesOverlap G (none,false) (none,true)))
            (hT.prodMk_nhds tendsto_const_nhds)
            (hmV.mono fun m hm => Set.mk_mem_prod hm (mem_univ _))
          have hY := wt_seq_lim hcont (Set.mk_mem_prod hvV (mem_univ G))
            (a := fun m => ((vm m, y), G))
            (hT.prodMk_nhds tendsto_const_nhds)
            (hmV.mono fun m hm => Set.mk_mem_prod hm (mem_univ _))
          have hL := (hX.sub (hY.const_mul (expectedSelfOverlap x.D y))).const_mul (K y)
          rw [readout d.v y hvV]
          refine hL.congr' ?_
          filter_upwards [hev, hmV] with m hm hmV'
          show _ = (Ioo (tm m) q).indicator (fun y => K y * wtPair x.D (vm m) G y) y
          rw [indicator_of_mem (show y ∈ Ioo (tm m) q from ⟨hm, hyq⟩), readout _ _ hmV']
        · rw [indicator_of_notMem (fun h : y ∈ Ioo d.t q => hyq h.2)]
          refine tendsto_const_nhds.congr' (.of_forall fun m => ?_)
          exact (indicator_of_notMem (fun h : y ∈ Ioo (tm m) q => hyq h.2) _).symm
  simp only [integral_indicator measurableSet_Ioo] at hdct

  have hsl : ContinuousOn (f.T.slope (n+1)) (jointContinuation x.D n (· ≤ ·) ×ˢ univ) :=
    (f.ready n).2.2.2.2.1
  have hq1 : d.v (Fin.last n) ≤ q := by rw [hlast]; exact hq.1
  have hL1 := wt_seq_lim hsl
    (Set.mk_mem_prod (wt_cont_mk (u := d.v) (q := q) hmono hmem hq1 hq.2) (mem_univ G))
    (a := fun m => ((vm m, q), G))
    ((hvm.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)
    (hevq.mono fun m hm =>
      Set.mk_mem_prod (wt_cont_mk (u := vm m) (q := q) (hmonom m) (hU m).2 hm.le hq.2)
        (mem_univ _))
  have ht1 : d.v (Fin.last n) ≤ d.t := hlast.le
  have hL2 := wt_seq_lim hsl
    (Set.mk_mem_prod (wt_cont_mk (u := d.v) (q := d.t) hmono hmem ht1 htmem.1.2) (mem_univ G))
    (a := fun m => ((vm m, tm m), G))
    ((hvm.prodMk_nhds htm).prodMk_nhds tendsto_const_nhds)
    (.of_forall fun m => Set.mk_mem_prod
      (wt_cont_mk (u := vm m) (q := tm m) (hmonom m) (hU m).2 le_rfl ((hU m).2 _).1.2)
        (mem_univ _))
  have hL3 := wt_seq_lim hcont (Set.mk_mem_prod d.chart (mem_univ (fun w => (G w)^2)))
    (a := fun m => ((vm m, tm m), fun w => (G w)^2))
    ((hvm.prodMk_nhds htm).prodMk_nhds tendsto_const_nhds)
    (.of_forall fun m => Set.mk_mem_prod (hchart m) (mem_univ _))
  have hvc := (Heat.CompactRow.trialVarianceClock_properties x.D f.hc).1
  have hL4 : Tendsto (fun m => (varianceMap x.D q : ℝ) - varianceMap x.D (tm m)) atTop
      (𝓝 ((varianceMap x.D q : ℝ) - varianceMap x.D d.t)) :=
    tendsto_const_nhds.sub (((continuous_subtype_val.comp hvc).tendsto _).comp htm)
  have hth := wt_thermal_continuous x.D f.ht.1
  have hL5 : Tendsto (fun m => x.r^(7/5:ℝ) + ∑ i, Real.sqrt (physicalThermalSquare x.D (vm m i)))
      atTop (𝓝 (x.r^(7/5:ℝ) + ∑ i, Real.sqrt (physicalThermalSquare x.D (d.v i)))) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      ((Real.continuous_sqrt.comp hth).tendsto _).comp
        (((continuous_apply i).tendsto _).comp hvm))
  have hLHS := ((hL1.sub hL2).sub hdct).abs
  have hsz := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).add
    ((Real.continuous_sqrt.tendsto _).comp hL3)
  have hpr := (tendsto_const_nhds (x := Sides.price (n+1) k)).mul hsz
  refine le_of_tendsto_of_tendsto hLHS ((hpr.mul hL4).mul hL5) ?_
  filter_upwards [hevq] with m hm
  exact hS (dm m) (hstrict m) q ⟨hm.le, hq.2⟩

public theorem MovingWeakTrace : SKSharp.MovingWeakTraceStatement := by
  intro hR hO hS s
  filter_upwards [hS s] with k hk
  filter_upwards [hk] with n hn
  intro x f h d
  cases h with
  | zero => exact d.last.choose.elim0
  | succ h => exact wt_main d k hR hO (fun d' hd' => hn x f (h+1) d' hd')

end

end SKSharp.Short.Proofs
