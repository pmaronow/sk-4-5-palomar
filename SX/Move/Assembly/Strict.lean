module
public import SX.Move.Statements.Strict

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

set_option maxHeartbeats 700000 in
theorem moveLabels_of_names (run : MoveRunNamesStatement)
    (physical : MovePhysicalNamesStatement) (scalar : MoveScalarNamesStatement) :
    MoveLabelsStatement := by
  intro D ht m Q P fin G a b hab B v T hT hL
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  have h₁ (π : Equiv.Perm ℕ) (i : ℕ) :
      jointOff D ht Q G a b B i v = jointOff D ht Q G a b B (π i) v := by
    unfold jointOff linearResponseOff
    apply congrArg (fun r : ℝ => Q.alpha/2 * r)
    apply (run P T hT hL π w i _ _).1
    intro U ho hl
    obtain ⟨hF,hg⟩ := physical D ht P G π U (hl.symm ▸ (active {i}).nodup) i
    have hs := (scalar D m Q P a b hab π U ho i).1 hl
    simp only [clockGateProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,hF,hs]
    exact congrArg (fun r : ℝ => r * _) (hg v false)
  have h₂ (π : Equiv.Perm ℕ) (i l : ℕ) (hil : i ≠ l) :
      jointSecond D ht Q G a b B i l v = jointSecond D ht Q G a b B (π i) (π l) v := by
    unfold jointSecond linearResponseSecond
    apply congrArg (fun r : ℝ => Q.alpha/2 * r)
    apply congrArg (fun r : ℝ => Q.scalarRate/2 * r)
    apply (run P T hT hL π w i _ _).2 l hil
    intro U ho hl
    have hn : U.labels.Nodup := hl.symm ▸ (active {i,l}).nodup
    obtain ⟨hF,hg⟩ := physical D ht P G π U hn i
    have hk := (physical D ht P G π U hn l).2
    have hs := (scalar D m Q P a b hab π U ho i).2 l hil hl
    simp only [clockGateProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,hF,hs]
    exact congrArg (fun r : ℝ => r * _) (congrArg₂ (· * ·) (hg v false) (hk v true))
  constructor
  · intro i
    simpa only [Equiv.swap_apply_left] using h₁ (Equiv.swap i 0) i
  · intro i l hil
    let σ := Equiv.swap i 0
    let τ := Equiv.swap (σ l) 1
    have hi : σ i = 0 := Equiv.swap_apply_left i 0
    have hne : 0 ≠ σ l := by rw [← hi]; exact σ.injective.ne hil
    have h0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hne zero_ne_one
    have h1 : τ (σ l) = 1 := Equiv.swap_apply_left _ _
    simpa only [Equiv.trans_apply,hi,h0,h1] using h₂ (σ.trans τ) i l hil

set_option maxHeartbeats 800000 in
theorem moveSplitIntegral_of_charts (names : MoveLabelsStatement)
    (physical : MovePhysicalChartStatement) (scalar : MoveScalarChartStatement)
    (off : MoveOffBottomStatement) (deriv : MoveDerivativeIntegralStatement)
    (second : MoveSecondBottomStatement) : SplitIntegralStatement := by
  intro D n hn hN ht hc mass P fin G a b hab hG B t q _ hOld htq hq T hT hL
    Q ψ x y Z i l hil f g U
  let : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨q,htq⟩
  have hP := physical P a b B t q hOld htq hT hL
  obtain ⟨z,hz⟩ := second D n hn hN ht hc mass P G a b hab B t (htq.trans hq) hP
  have hz' : Z = z := hz.limUnder_eq
  have hg : Tendsto g (𝓝[>] t) (𝓝 Z) := by
    rw [hz']
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with v hv
    obtain ⟨hvO,hvL⟩ := hP v hv
    exact ((names D ht.1 n Q P G a b hab B v hvO.2 hvL).2 i l hil).symm
  obtain ⟨S,hS,hReady,hInv⟩ := scalar D hc P a b B t hOld hP
  obtain ⟨_,hφ,_,hTop⟩ := CompactRow.trialVarianceClock_properties D hc
  have hxy := hφ htq
  have hy : varianceMap D q < 1 := (hφ hq).trans_eq hTop
  have hσ (v : Level) : (trialClockEquiv D hc).symm (varianceMap D v) = v := by
    rw [← trialClockEquiv_eq D hc,Homeomorph.symm_apply_apply]
  have hOff := off D n hn hN ht hc mass P G a b hab hG S t (hxy.trans hy) hS hReady i
  simp only [hInv,hσ] at hOff
  have hf : Tendsto f (𝓝[>] t) (𝓝 (Q.alpha/2 *
      scalarLinearRightExtension D hc ht.1 G a b i (imageProfile D) S x)) :=
    tendsto_const_nhds.mul hOff
  have hIoc (v : Level) (hv : v ∈ Ioc (varianceMap D t) (varianceMap D q)) :=
    hReady v ⟨hv.1,hv.2.trans_lt hy⟩
  have hi := deriv D n hn hN ht hc mass P G a b hab S _ _ hxy hy hS hIoc i l hil
  have he := linearResponseOff_integrated_fromRight D hn hN ht hc mass G a b hab hG i l hil S
    _ _ 1 hxy hy hS hIoc
  simp only [hInv,hσ] at hi he
  refine ⟨hg, ?_, hi.const_mul (Q.alpha/2), ?_⟩
  · rw [hf.limUnder_eq]
    exact hf
  · rw [hf.limUnder_eq]
    unfold U g jointSecond
    rw [intervalIntegral.integral_const_mul,he,mul_sub]
    rfl

theorem moveStrict_of_children (run : MoveRunNamesStatement)
    (charge : MovePhysicalNamesStatement) (moment : MoveScalarNamesStatement)
    (physical : MovePhysicalChartStatement) (scalar : MoveScalarChartStatement)
    (off : MoveOffBottomStatement) (deriv : MoveDerivativeIntegralStatement)
    (second : MoveSecondBottomStatement) : MoveLabelsStatement ∧ SplitIntegralStatement := by
  have names := moveLabels_of_names run charge moment
  exact ⟨names,moveSplitIntegral_of_charts names physical scalar off deriv second⟩

theorem moveStrict_of_parts (h : MoveStrictPartsStatement) :
    MoveLabelsStatement ∧ SplitIntegralStatement := by
  obtain ⟨run,charge,moment,physical,scalar,off,deriv,second⟩ := h
  exact moveStrict_of_children run charge moment physical scalar off deriv second

end
end SKSharp
