module
public import WeakClock
public import KSitesLinearTests
public import KSitesDiagonalRow
public import QuantitativeFollowup.ScalarResponseDomination

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Scalar

variable {X K : Type}

theorem CompactTree.run_nativeScalar_eq_ofFree (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s∈Icc 0 1) (hμ : μ∈scalarFloor s) (a : ClockLevel) (xs : List X)
    (T : CompactTree X) (hTo : T.orderedForks) (hTb : Sites.Before a T) (f : CompactTree X → ℝ) :
    T.run (nativeScalarWeights μ s) a xs f =
      T.run (.ofFree s (parisiFreeMeasure μ s)) a xs f :=
  T.run_eq_positive_weights (w := nativeScalarWeights μ s) (W := .ofFree s (parisiFreeMeasure μ s)) rfl (nativeScalarWeights_left_eq_ofFree μ s hs hμ)
    (fun q _ => nativeScalarWeights_right_eq_ofFree μ s hs hμ q) a xs hTo hTb f

def profileTreeTests {l : Filter K} (μk : K → Paper.ParisiMeasure) (μ : Paper.ParisiMeasure)
    (hμk : Tendsto μk l (𝓝 μ)) (f : Paper.ParisiMeasure → CompactTree X → ℝ)
    (hc : ∀ S : CompactShape X, Continuous (fun p : Paper.ParisiMeasure×clocks S =>
      f p.1 (CompactShape.realize S p.2)))
    (B : ℝ) (hB : 0≤B) (hbf : ∀ μ U, ‖f μ U‖≤B) : TreeTests l X where
  grid k := f (μk k)
  limit := f μ
  measurable k S := by
    let _ : BorelSpace (clocks S) := clockBorel S
    exact ((hc S).comp (continuous_const.prodMk continuous_id)).measurable
  bounded _ := ⟨B,hB,fun k U _ => hbf (μk k) U⟩
  converge S p q hp := (hc S).continuousAt.tendsto.comp (hμk.prodMk_nhds ((clockTendsto_iff _ _ _).mp hp))

set_option maxHeartbeats 1400000 in
theorem CompactTree.run_nativeScalar_clockGates_converge {l : Filter K} [l.IsCountablyGenerated]
    (μk : K → Paper.ParisiMeasure) (μ : Paper.ParisiMeasure) (hμk : Tendsto μk l (𝓝 μ))
    (s : ℝ) (hs : s∈Icc 0 1) (hμ : μ∈scalarFloor s) (hfloork : ∀ k, μk k∈scalarFloor s)
    (hν : ∀ r, parisiFreeMeasure μ s {r}=0) (round : K → ClockLevel → ClockLevel)
    (hr : ∀ k, Measurable (round k)) (hrlim : ∀ r, Tendsto (fun k => round k r) l (𝓝 r))
    (hmaps : ∀ k, (parisiFreeMeasure μ s).map (round k)=parisiFreeMeasure (μk k) s)
    (a q : ClockLevel) (hq₀ : 0<q) (hq₁ : q<1) (xs : List X) (gs : List (ClockGate X))
    (T : CompactTree X) (hTo : T.orderedForks) (hTb : Sites.Before a T)
    (f : Paper.ParisiMeasure → CompactTree X → ℝ)
    (hc : ∀ S : CompactShape X, Continuous (fun p : Paper.ParisiMeasure×clocks S =>
      f p.1 (CompactShape.realize S p.2)))
    (B : ℝ) (hB : 0≤B) (hbf : ∀ μ U, ‖f μ U‖≤B) :
    Tendsto (fun k => T.run (nativeScalarWeights (μk k) s) a xs
      (fun U => clockGateProduct (hardClockGate q) gs U*f (μk k) U)) l
      (𝓝 (T.run (nativeScalarWeights μ s) a xs (fun U => clockGateProduct (hardClockGate q) gs U*f μ U))) := by
  let F := profileTreeTests μk μ hμk f hc B hB hbf
  have hLim : TreeTestMeasurable (fun _ : Unit => F.limit) := by
    intro S
    let _ : BorelSpace (clocks S) := clockBorel S
    exact ((hc S).comp (continuous_const.prodMk continuous_snd)).measurable
  have he := F.run_clockGate_converge hν round hr hrlim s a q hq₀ hq₁ xs gs T hB
    (fun k U => hbf (μk k) U) (hbf μ) hLim
  rw [T.run_nativeScalar_eq_ofFree μ s hs hμ a xs hTo hTb]
  have hrun (k : K) : T.run (nativeScalarWeights (μk k) s) a xs
      (fun U => clockGateProduct (hardClockGate q) gs U*f (μk k) U) =
    T.run (.ofFree s ((parisiFreeMeasure μ s).map (round k))) a xs
      (fun U => clockGateProduct (hardClockGate q) gs U*F.grid k U) := by
    rw [T.run_nativeScalar_eq_ofFree (μk k) s hs (hfloork k) a xs hTo hTb,hmaps]
    rfl
  simpa only [hrun,F,profileTreeTests] using he

namespace Sites

open MarkedNames

variable {O : Type} [Fintype O]

omit [Fintype O] in
theorem scalarLinearTieValue_tendsto_profile (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (S : Spine (Name O)) (q : ClockLevel)
    {l : Filter K} (μk : K → Paper.ParisiMeasure) (μ : Paper.ParisiMeasure) (hμk : Tendsto μk l (𝓝 μ)) :
    Tendsto (fun k => scalarLinearTieValue D clock ht G i (μk k) S q) l
      (𝓝 (scalarLinearTieValue D clock ht G i μ S q)) := by
  have hβ : siteScalarBeta D≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have h := (continuous_scalarGammaPrime_parameter (siteScalarBeta D) hβ).continuousAt.tendsto.comp
    (hμk.prodMk_nhds (tendsto_const_nhds (x := q)))
  simpa only [scalarLinearTieValue,Function.comp_def] using
    ((((h.const_mul (2:ℝ))).div_const ((siteScalarBeta D)^2)).const_mul
      (scalarClockResponse D clock ht G i (S.plug (scalarPairTree (mark i false) (mark i true) q))))

end Sites
end
end SKSharp.Heat
