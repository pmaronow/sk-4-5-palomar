module
public import KMovingSpineChart
public import HeatCompactRunLimit

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Scalar

variable {X : Type}

theorem CompactTree.continuous_retimeWindow_run_of_atomless
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hν : ∀ p,ν {p}=0)
    (s : ℝ) (a q : ClockLevel) (xs : List X) (T : CompactTree X) (f : CompactTree X → ℝ)
    (hc : ∀ V : CompactShape X, Continuous (fun p : clocks V => f (CompactShape.realize V p)))
    (B : ℝ) (hB : 0≤B) (hf : ∀ U, ‖f U‖≤B) :
    Continuous (fun r : ℝ => (retimeWindow q r T).run (.ofFree s ν) a xs f) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  let F : TreeTests (𝓝 r) X :=
    ⟨fun _ => f,f,(fun _ U => by
      let _ : BorelSpace (clocks U) := clockBorel U
      exact (hc U).measurable),fun _ => ⟨B,hB,fun _ U _ => hf U⟩,
      fun U _ _ hp => (hc U).continuousAt.tendsto.comp ((clockTendsto_iff _ _ _).mp hp)⟩
  let U := (shapeOf T).1
  let p := (shapeOf T).2
  let g (t : ℝ) := Function.update id q (kernelLevel t)
  have hg := continuous_mapClocks_at_fixed g (continuous_windowClock_at q) U p
  have hlim : clockTendsto (𝓝 r) U (fun t => mapClocks (g t) U p) (mapClocks (g r) U p) :=
    (clockTendsto_iff _ _ _).mpr hg.continuousAt.tendsto
  have he := F.run_converge hν (fun _ => id) (fun _ => measurable_id) (fun _ => tendsto_const_nhds) s a xs U hlim
  simpa only [ContinuousAt,F,Measure.map_id,realize_mapClocks_retime,U,p,realize_shapeOf,g,retimeWindow] using he

theorem Spine.continuous_pairChart_run_of_atomless (S : Spine X)
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hν : ∀ p,ν {p}=0)
    (s : ℝ) (a : ClockLevel) (x y : X) (xs : List X) (f : CompactTree X → ℝ)
    {J : Set ClockLevel} {q : ClockLevel} (hS : S.avoidsWindow J) (hq : q∈J)
    (hc : ∀ V : CompactShape X, Continuous (fun p : clocks V => f (CompactShape.realize V p)))
    (B : ℝ) (hB : 0≤B) (hf : ∀ U, ‖f U‖≤B) :
    Continuous (fun r : ℝ => (S.pairChart x y (kernelLevel r)).run (.ofFree s ν) a xs f) := by
  simpa only [S.retimeWindow_pairChart x y J q hS hq] using
    (S.pairChart x y q).continuous_retimeWindow_run_of_atomless ν hν s a q xs f hc B hB hf

end
end SKSharp.Heat
