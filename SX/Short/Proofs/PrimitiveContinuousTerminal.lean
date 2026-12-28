module
public import SX.Short.Statements.PrimitiveExpansion

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity
open SKSharp.Primitive SKSharp.Thermal SKSharp.Heat.CompactShape

private theorem clip_continuous (b : ℝ) : Continuous (SKUpper.clip b) := by
  show Continuous fun x : ℝ => max (-b) (min b x)
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem retime_realize' {X : Type} (U : CompactTree X) (g : ClockLevel → ClockLevel) :
    U.retimeClocks g = CompactShape.realize (CompactShape.shapeOf U).1
      (CompactShape.mapClocks g (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2) := by
  rw [realize_mapClocks_retime, realize_shapeOf]

private theorem atTime_coord {β : ℝ} {r : Row β} {o : Order r} (T : Template o)
    (σ : ClockLevel → ClockLevel) (x : oldTimes o) (q : ClockLevel) :
    Tendsto (fun y => T.atTime y σ q) (𝓝 x) (𝓝 (T.atTime x σ q)) := by
  by_cases hq : q ∈ T.tree.forkNodes
  · have h1 : ∀ y, T.atTime y σ q = T.lift y q := fun y => by
      change SKSharp.Heat.Placement.panelAt T.tree (T.lift y) (Function.update σ 0 0) q = T.lift y q
      exact SKSharp.Heat.Placement.panelAt_of_mem _ _ _ hq
    rw [h1 x]
    exact Tendsto.congr (fun y => (h1 y).symm) (((continuous_apply q).comp T.clift).tendsto x)
  · have h1 : ∀ y, T.atTime y σ q = T.atTime x σ q := fun y => by
      change SKSharp.Heat.Placement.panelAt T.tree (T.lift y) (Function.update σ 0 0) q
        = SKSharp.Heat.Placement.panelAt T.tree (T.lift x) (Function.update σ 0 0) q
      rw [SKSharp.Heat.Placement.panelAt_of_nmem _ _ _ hq,
        SKSharp.Heat.Placement.panelAt_of_nmem _ _ _ hq]
    exact Tendsto.congr (fun y => (h1 y).symm) tendsto_const_nhds

private theorem markedFluctuation_continuous {O : Type} [Fintype O] (D : Trial) (i : ℕ)
    (t : CompactShape (Name O)) (w : Name O → Configuration D.N) :
    Continuous (fun q : clocks t => markedFluctuation D i (CompactShape.realize t q) w) := by
  have hMean : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)
  simp only [markedFluctuation, shareLeaf_realize]
  by_cases h : coincide (mark i false) (mark i true) t
  · simp only [h, ite_true]
    exact continuous_const
  · simp only [h, ite_false]
    exact continuous_const.sub (hMean.comp (continuous_sharedLevel _ _ t))

private theorem productEndpoint_continuous {O : Type} [Fintype O] (D : Trial) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (G : (O → Configuration D.N) → ℝ) (A : Labels)
    (t : CompactShape (Name O)) :
    ∀ z, Continuous (fun q : clocks t => productEndpointFamily D φ G A t q z) := by
  intro z
  simp only [productEndpointFamily]
  refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  exact hφ.comp (markedFluctuation_continuous D i t _)

private theorem cubic_tendsto {K : Type} {l : Filter K} [l.IsCountablyGenerated] {O : Type}
    [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    (t : CompactShape (Name O)) {q : K → clocks t} {c : clocks t} (hq : Tendsto q l (𝓝 c)) :
    Tendsto (fun k => endpointCubicTest D ht Q φ G L A (CompactShape.realize t (q k))) l
      (𝓝 (endpointCubicTest D ht Q φ G L A (CompactShape.realize t c))) := by
  have hqc : clockTendsto l t q c := (clockTendsto_iff t q c).mpr hq
  have hP := endpointValue_tendsto (D := trialCompleted D ht) (a := D.s)
    (μs := fun _ : K => D.profile.val) (μ := D.profile.val) tendsto_const_nhds
    monotone_id rfl continuous_id (fun _ => productEndpointFamily D φ G A)
    (productEndpointFamily D φ G A) t hqc
    (fun z => ((productEndpoint_continuous D φ hφ G A t z).tendsto c).comp hq)
  have hS : Tendsto (fun k => scalarFactor Q D.profile.val L A (CompactShape.realize t (q k))) l
      (𝓝 (scalarFactor Q D.profile.val L A (CompactShape.realize t c))) := by
    refine cumulant_tendsto
      (m := fun k b U => Q.m D.profile.val L b U (CompactShape.realize t (q k)))
      (M := fun b U => Q.m D.profile.val L b U (CompactShape.realize t c)) A fun b U _ => ?_
    exact endpointValue_tendsto Q.scalarModel Q.floor tendsto_const_nhds Q.levelClock_mono
      Q.levelClock_zero Q.levelClock_continuous (fun _ => scalarObservable L b U)
      (scalarObservable L b U) t hqc (fun _ => tendsto_const_nhds)
  exact hS.mul hP

private theorem cubic_retime_tendsto {K : Type} {l : Filter K} [l.IsCountablyGenerated]
    {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (G : (O → Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (A : Labels) (U : CompactTree (Name O))
    (τ : K → ClockLevel → ClockLevel) (v : ClockLevel → ClockLevel)
    (hτ : ∀ p, Tendsto (fun k => τ k p) l (𝓝 (v p))) :
    Tendsto (fun k => endpointCubicTest D ht Q φ G L A (U.retimeClocks (τ k))) l
      (𝓝 (endpointCubicTest D ht Q φ G L A (U.retimeClocks v))) := by
  have hq := treeClockTendsto_retime (CompactShape.shapeOf U).1 (CompactShape.shapeOf U).2 hτ
  simp only [retime_realize']
  exact cubic_tendsto D ht Q φ hφ G L A (CompactShape.shapeOf U).1 ((clockTendsto_iff _ _ _).mp hq)

public theorem PrimitiveContinuousTerminal : SKSharp.Primitive.ContinuousTerminalStatement := by
  intro β r o T R _hR G _hG σ
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact cubic_retime_tendsto (l := 𝓝 x) r.D r.ht.1 r.Q (SKUpper.clip o.b) (clip_continuous o.b)
    G (feature o) (marksA o) R.tree (fun y => T.atTime y σ) (T.atTime x σ)
    (fun p => atTime_coord T σ x p)

end SKSharp.Short.Proofs
