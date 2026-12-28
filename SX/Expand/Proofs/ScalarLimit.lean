module
public import SX.Expand.Statements.Endpoints

namespace SKSharp.Expand.Proofs

open MeasureTheory Set Filter
open scoped Topology Classical
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Cavity

private theorem retime_realize {X : Type} (U : CompactTree X) (g : ClockLevel → ClockLevel) :
    U.retimeClocks g =
      CompactShape.realize (shapeOf U).1 (mapClocks g (shapeOf U).1 (shapeOf U).2) := by
  rw [realize_mapClocks_retime, realize_shapeOf]

private theorem scalarMoment_tendsto {O : Type} [Fintype O] {n : ℕ}
    (Q : SKSharp.Heat.CompactRow n) (μ : Paper.ParisiMeasure) (L : (O → Bool) → ℝ)
    (b : Bool) (V : SKSharp.Cavity.Labels) (U : CompactTree (SKSharp.Heat.MarkedNames.Name O))
    (r : ℕ → SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (v : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (hr : ∀ p, Tendsto (fun k => r k p) atTop (𝓝 (v p))) :
    Tendsto (fun k => Q.m μ L b V (U.retimeClocks (r k))) atTop
      (𝓝 (Q.m μ L b V (U.retimeClocks v))) := by
  have hq := treeClockTendsto_retime (shapeOf U).1 (shapeOf U).2 (f := r) (F := v) hr
  simp only [retime_realize]
  exact endpointValue_tendsto Q.scalarModel Q.floor tendsto_const_nhds Q.levelClock_mono
    Q.levelClock_zero Q.levelClock_continuous (fun _ => scalarObservable L b V)
    (scalarObservable L b V) (shapeOf U).1 hq (fun _ => tendsto_const_nhds)

public theorem ScalarLimit : SKSharp.ExpScalarLimitStatement := by
  intro D m Q j A U r v hr
  exact cumulant_tendsto (l := atTop)
    (m := fun k b V => Q.m D.profile.val
      (SKSharp.Heat.Sites.pair ((none, false) : SKSharp.JointName j) (none, true)) b V
      (U.retimeClocks (r k)))
    (M := fun b V => Q.m D.profile.val
      (SKSharp.Heat.Sites.pair ((none, false) : SKSharp.JointName j) (none, true)) b V
      (U.retimeClocks v))
    A (fun b V _ => scalarMoment_tendsto Q D.profile.val _ b V U r v hr)

end SKSharp.Expand.Proofs
