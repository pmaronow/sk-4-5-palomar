module
public import SX.Expand.Statements.Endpoints

namespace SKSharp.Expand.Proofs

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Classical
open SKSharp SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites
  SKSharp.Heat.CompactShape SKSharp.Heat.MarkedNames SKSharp.Cavity
  SKSharp.Thermal SKUpper QuantitativePaper QuantitativeFollowup

private theorem physical_retime_realize {X : Type} (U : CompactTree X)
    (r : ClockLevel → ClockLevel) :
    U.retimeClocks r =
      CompactShape.realize (shapeOf U).1 (mapClocks r (shapeOf U).1 (shapeOf U).2) := by
  rw [realize_mapClocks_retime, realize_shapeOf]

private theorem physical_observable_tendsto {j : ℕ} (D : Trial) (A : Labels)
    (G : ℕ → JointTest j D.N) (g : JointTest j D.N)
    (hG : Tendsto G atTop (𝓝 g)) (S : CompactShape (Name (JointName j)))
    (c : clocks S) (r : ℕ → Times) (v : Times)
    (hq : clockTendsto atTop S (fun n => mapClocks (r n) S c) (mapClocks v S c))
    (σ : Outcome (Configuration D.N) S) :
    Tendsto (fun n => jointPhysicalTest D (G n) A S (mapClocks (r n) S c) σ)
      atTop (𝓝 (jointPhysicalTest D g A S (mapClocks v S c) σ)) := by
  let w : JointName j → Configuration D.N := old (readName S σ)
  have htest : Tendsto (fun n => G n w) atTop (𝓝 (g w)) :=
    (tendsto_pi_nhds.mp hG) w
  have hprod : Tendsto
      (fun n => jointPhysicalTest D (fun _ : JointName j → Configuration D.N => 1)
        A S (mapClocks (r n) S c) σ)
      atTop
      (𝓝 (jointPhysicalTest D (fun _ : JointName j → Configuration D.N => 1)
        A S (mapClocks v S c) σ)) := by
    exact (jointPhysicalTest_continuous D
      (fun _ : JointName j → Configuration D.N => 1) A S σ).continuousAt.tendsto.comp
        ((clockTendsto_iff S _ _).mp hq)
  have hdecomp :
      (fun n => jointPhysicalTest D (G n) A S (mapClocks (r n) S c) σ) =
        (fun n => G n w) *
          (fun n => jointPhysicalTest D
            (fun _ : JointName j → Configuration D.N => 1) A S
            (mapClocks (r n) S c) σ) := by
    funext n
    simp [jointPhysicalTest, w]
  rw [hdecomp]
  change Tendsto
    (fun n => G n w * jointPhysicalTest D
      (fun _ : JointName j → Configuration D.N => 1) A S (mapClocks (r n) S c) σ)
    atTop (𝓝 (jointPhysicalTest D g A S (mapClocks v S c) σ))
  simpa [jointPhysicalTest, w] using htest.mul hprod

public theorem PhysicalLimit : SKSharp.ExpPhysicalLimitStatement := by
  intro D ht j A G g hG U r v hr
  let S : CompactShape (Name (JointName j)) := (shapeOf U).1
  let c : clocks S := (shapeOf U).2
  have hq : clockTendsto atTop S (fun n => mapClocks (r n) S c) (mapClocks v S c) :=
    treeClockTendsto_retime S c hr
  have hμ : Tendsto (fun _ : ℕ => D.profile.val) atTop (𝓝 D.profile.val) := tendsto_const_nhds
  have hlim := endpointValue_tendsto (D := trialCompleted D ht) (a := D.s)
    (μs := fun _ : ℕ => D.profile.val) (μ := D.profile.val) hμ
    monotone_id rfl continuous_id
    (fun n => jointPhysicalTest D (G n) A) (jointPhysicalTest D g A) S hq
    (physical_observable_tendsto D A G g hG S c r v hq)
  simpa only [expPhysical, clippedProductMoment, physical_retime_realize] using hlim

end SKSharp.Expand.Proofs
