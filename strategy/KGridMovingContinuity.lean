module
public import KClockKnot
public import KMovingSpineChart

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Scalar

variable {X : Type}

theorem exists_left_grid_gap {R : Type*} [LinearOrder R] (N : Finset R)
    {a p : R} (ha : a∈N) (hap : a<p) :
    ∃ l : R, a≤l ∧ l<p ∧ ∀ q∈N, q∉Ioo l p := by
  let A := N.filter (· < p)
  have hA : A.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hap⟩⟩
  let l := A.max' hA
  have hl : l∈A := A.max'_mem hA
  refine ⟨l,A.le_max' a (Finset.mem_filter.mpr ⟨ha,hap⟩),(Finset.mem_filter.mp hl).2,?_⟩
  exact fun q hq hqp => hqp.1.not_ge (A.le_max' q (Finset.mem_filter.mpr ⟨hq,hqp.2⟩))

theorem exists_right_grid_gap {R : Type*} [LinearOrder R] (N : Finset R)
    {p b : R} (hb : b∈N) (hpb : p<b) :
    ∃ u : R, u≤b ∧ p<u ∧ ∀ q∈N, q∉Ioo p u := by
  let A := N.filter (p < ·)
  have hA : A.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,hpb⟩⟩
  let u := A.min' hA
  have hu : u∈A := A.min'_mem hA
  refine ⟨u,A.min'_le b (Finset.mem_filter.mpr ⟨hb,hpb⟩),(Finset.mem_filter.mp hu).2,?_⟩
  exact fun q hq hqp => hqp.2.not_ge (A.min'_le q (Finset.mem_filter.mpr ⟨hq,hqp.1⟩))

theorem null_Ioo_of_ae_mem_finset (ν : Measure ClockLevel) (N : Finset ClockLevel)
    (hN : ∀ᵐ q ∂ν, q∈N) (l u : ClockLevel) (h : ∀ q∈N, q∉Ioo l u) : ν (Ioo l u)=0 := by
  have he : Ioo l u =ᵐ[ν] (∅ : Set ClockLevel) := by
    filter_upwards [hN] with q hq
    exact propext ⟨fun e => (h q hq e).elim,False.elim⟩
  rw [measure_congr he,measure_empty]

theorem exists_open_grid_cell (ν : Measure ClockLevel) (N : Finset ClockLevel)
    (hN : ∀ᵐ q ∂ν, q∈N) {a p b : ClockLevel} (ha : a∈N) (hb : b∈N)
    (hp : p∈Ioo a b) (hpN : p∉N) :
    ∃ l u : ClockLevel, a≤l ∧ u≤b ∧ p∈Ioo l u ∧ ν (Ioo l u)=0 := by
  obtain ⟨l,hal,hlp,hL⟩ := exists_left_grid_gap N ha hp.1
  obtain ⟨u,hub,hpu,hR⟩ := exists_right_grid_gap N hb hp.2
  refine ⟨l,u,hal,hub,⟨hlp,hpu⟩,null_Ioo_of_ae_mem_finset ν N hN l u ?_⟩
  intro q hq hqu
  rcases lt_trichotomy q p with h|rfl|h
  · exact hL q hq ⟨hqu.1,h⟩
  · exact hpN hq
  · exact hR q hq ⟨h,hqu.2⟩

set_option maxHeartbeats 1250000 in

theorem Spine.continuousOn_pairChart_gridRun (S : Spine X) (x y : X)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ)
    (N : Finset ClockLevel) (hN : ∀ᵐ q ∂ν, q∈N) (a b : ClockLevel)
    (haN : a∈N) (hbN : b∈N) (ha : 0<a) (hab : a<b)
    (hS : S.avoidsWindow (Icc a b))
    (hO : (S.pairChart x y a).orderedForks) (hA : Sites.Before 0 (S.pairChart x y a))
    (hR : (S.pairChart x y a).Reduced) (xs : List X)
    (f : CompactTree X → ℝ) (hf : Deletion.Ready f)
    (hc : ∀ U : CompactShape X, Continuous (fun p : clocks U => f (CompactShape.realize U p))) :
    ContinuousOn (fun r : ℝ => (S.pairChart x y (kernelLevel r)).run (.ofFree s ν) 0 xs f) (Icc (a:ℝ) b) := by
  let T := S.pairChart x y
  let F (r : ℝ) := (T (kernelLevel r)).run (.ofFree s ν) 0 xs f
  have hGeom {p : ClockLevel} (hp : a≤p) := S.pairChart_at_least x y ha hp hO hA hR
  have hSide (l u p : ClockLevel) (hal : a≤l) (hub : u≤b) (hlu : l<u)
      (hp : p∈Icc l u) (hGap : ν (Ioo l u)=0) :
      Tendsto F (𝓝[Ioo (l:ℝ) (u:ℝ)] (p:ℝ)) (𝓝 (F p)) := by
    obtain ⟨q,hq₁,hq₂⟩ := exists_between hlu
    have hq : q∈Ioo l u := ⟨hq₁,hq₂⟩
    have hSub : Ioo l u⊆Icc a b := fun z (h : z∈Ioo l u) =>
      ⟨hal.trans h.1.le,h.2.le.trans hub⟩
    have hWindow : S.avoidsWindow (Ioo l u) := S.avoidsWindow_mono hSub hS
    have hRet (r : ℝ) : retimeWindow q r (T q)=T (kernelLevel r) :=
      S.retimeWindow_pairChart x y _ q hWindow hq r
    have he : Rearranged (retimeWindow q p (T q)) (T p) := by
      rw [hRet,kernelLevel_coe]
      exact Rearranged.refl _
    have hh := (T q).tendsto_window_run_at_knot ν s 0 l q u p bot_le hq hp hGap xs
      (T p) (hGeom (hal.trans hq₁.le)).1 (hGeom (hal.trans hq₁.le)).2.1
      (S.windowForks_pairChart x y _ q hWindow hq) he (hGeom (hal.trans hp.1)).1 (hGeom (hal.trans hp.1)).2.1
      (fun _ => f) (fun U => by
        exact (hf.meas U).comp (measurable_const.prodMk measurable_snd
          (f := fun _ : ℝ×clocks U => ())))
      (fun k => by
        obtain ⟨C,hC,hB⟩ := hf.bound k
        exact ⟨C,hC,fun _ U hU => hB U hU⟩)
      hf (fun U => (continuous_retimeWindow_test f hc q U).continuousAt.continuousWithinAt)
    simpa only [hRet,F,kernelLevel_coe] using hh
  intro r hr
  have hr' : r∈Icc (0:ℝ) 1 := ⟨a.property.1.trans hr.1,hr.2.trans b.property.2⟩
  let p := kernelLevel r
  have hp : (p:ℝ)=r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr')
  have hps : p∈Icc a b := by
    change (a:ℝ)≤(p:ℝ) ∧ (p:ℝ)≤b
    rwa [hp]
  have hl (h : a<p) : ContinuousWithinAt F (Iio (p:ℝ)) p := by
    obtain ⟨l,hal,hlp,hL⟩ := exists_left_grid_gap N haN h
    rw [← continuousWithinAt_Ioo_iff_Iio (show (l:ℝ)<p from hlp)]
    exact hSide l p p hal hps.2 hlp ⟨hlp.le,le_rfl⟩ (null_Ioo_of_ae_mem_finset ν N hN l p hL)
  have hu (h : p<b) : ContinuousWithinAt F (Ioi (p:ℝ)) p := by
    obtain ⟨u,hub,hpu,hU⟩ := exists_right_grid_gap N hbN h
    have hh := hSide p u p hps.1 hub hpu ⟨le_rfl,hpu.le⟩ (null_Ioo_of_ae_mem_finset ν N hN p u hU)
    rwa [nhdsWithin_Ioo_eq_nhdsGT (show (p:ℝ)<u from hpu)] at hh
  change ContinuousWithinAt F (Icc (a:ℝ) b) r
  rw [← hp]
  rcases lt_or_eq_of_le hps.1 with hlp|hlp
  · rcases lt_or_eq_of_le hps.2 with hpu|hpu
    · exact ((continuousAt_iff_continuous_left'_right').mpr ⟨hl hlp,hu hpu⟩).continuousWithinAt
    · subst b
      have he := continuousWithinAt_Iio_iff_Iic.mp (hl hlp)
      exact he.mono (fun _ h => h.2)
  · subst a
    have he := continuousWithinAt_Ioi_iff_Ici.mp (hu hab)
    exact he.mono (fun _ h => h.1)

end
end SKSharp.Heat
