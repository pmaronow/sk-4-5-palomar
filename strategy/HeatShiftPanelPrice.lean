module
public import HeatCubicPanelPrice
public import HeatShiftPanelPiece

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic
open SKSharp.Heat.Placement SKSharp.Moving MarkedNames Cavity

variable {O Y : Type} [Fintype O] [MeasurableSpace Y] (D : Trial) {n k : ℕ}

set_option maxHeartbeats 2000000 in
theorem panel_truncated_shift_majorant (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    {b C₀ : ℝ} (hb : 0≤b) (hC₀ : 0≤C₀)
    {V T : CompactTree (Name O)} {p : ClockLevel} {a c : Name O}
    {U S : Spine (Name O)} {B : Fin k → CompactTree (Name O)} (hf : Frame V p T a c (U.concat S) B)
    (hp : p∈T.forkNodes) (hp₁ : p≠1) (hu : U.avoidsWindow ↑T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes)
    (σ τ₀ : Times) (hσ : σ 1=1) (hτ₀ : τ₀ 1=1) (h₀ : ∀ q∉T.forkNodes,τ₀ q=σ q)
    (hRef : (V.retimeClocks τ₀).orderedForks)
    (A : Labels) (hA : V.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∉T.forkNodes)
    (hOff₀ : ∀ i∈A,τ₀ (V.sharedLevel (mark i false) (mark i true))≠τ₀ p)
    (τ : Y → Times) (G : Y → (O → Configuration D.N) → ℝ) (hG : ∀ x w,|G x w|≤C₀)
    (E : Finset (Name O)) (hE : ∀ z∈E,z∈T.labels ∧ z≠a ∧ z≠c)
    (hG' : ∀ (x : Y) (u v : Name O → Configuration D.N),(∀ z∈E,u z=v z) → G x (old u)=G x (old v))
    {χ : Measure Y} [IsFiniteMeasure χ] (winLo winHi v : Y→Level)
    (ha : Measurable (fun x => τ x p)) (hbClock : Measurable v)
    {e : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (winLo z) (winHi z)}≤e)
    (hDom : ∀ᵐ z ∂χ,winLo z≤τ z p ∧ τ z p≤v z ∧ v z≤winHi z)
    (hSupport : ∀ᵐ x ∂χ, (∀ q∉T.forkNodes,τ x q=σ q) ∧
      (V.retimeClocks (τ x)).orderedForks ∧
      (V.retimeClocks (Function.update (τ x) p (v x))).orderedForks)
    (hClockTop : ∀ᵐ x ∂χ,τ x 1=1)
    (hOff : ∀ᵐ x ∂χ,∀ i∈A,τ x (V.sharedLevel (mark i false) (mark i true))≠τ x p ∧
      τ x (V.sharedLevel (mark i false) (mark i true))≠v x) :
    Majorant χ (fun x => |truncatedProductMoment D hρ.1 b (G x) A
      (V.retimeClocks (Function.update (τ x) p (v x)))-
      truncatedProductMoment D hρ.1 b (G x) A (V.retimeClocks (τ x))|)
      (panelMovementBudget D (V.retimeClocks τ₀) (fun i => (B i).retimeClocks σ) A C₀ b e) := by
  let U₀ := U.retimeClocks σ
  let W (x : Y) := U₀.concat (S.retimeClocks (τ x))
  let C (i : Fin k) := (B i).retimeClocks σ
  let f (i : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)
  let left (i : ℕ) : Name O := mark i false
  let right (i : ℕ) : Name O := mark i true
  let J := usedChildren C A left right
  let F (K : Finset (Fin k)) (x : Y) := forkIncrementSum D (W x) C (armProduct D (W x) C A left right f)
      (exteriorProduct D (W x) C A left right f (G x ∘ old)) J K (τ x p) (v x)
  let L := J.powerset.filter (fun K => 2≤K.card)
  let Q (K : Finset (Fin k)) := panelSubsetBudget D (V.retimeClocks τ₀) C A K C₀ b e
  have hF (K : Finset (Fin k)) (hK : K∈L) : Majorant χ (fun x => |F K x|) (Q K) := by
    obtain ⟨hSub,hCard⟩ := Finset.mem_filter.mp hK
    let ij := twoChanges K hCard
    obtain ⟨hi,hj,hne⟩ := twoChanges_spec K hCard
    unfold Q panelSubsetBudget
    rw [dite_eq_left hCard]
    exact panel_single_increment_shift_price D hn hN hρ clock hν hb hC₀ hf hp hu hs σ τ₀ hσ hτ₀ h₀ hRef A hA hFresh hOff₀
      τ G hG winLo winHi v ha hbClock hOcc hDom hSupport K (i := ij.1) (j := ij.2) hi hj hne (Finset.mem_powerset.mp hSub)
  apply abs_sum_majorant χ L F Q hF
  filter_upwards [hSupport,hClockTop,hOff,hDom] with x hx hc hhOff hd
  have hpp : τ x p≤v x := hd.2.1
  have hNames (i : ℕ) (hi : i∈A) : mark i false∈V.labels ∧ mark i true∈V.labels :=
    ⟨hA ▸ (active_mark A i false).mpr hi,hA ▸ (active_mark A i true).mpr hi⟩
  have e := truncatedProductMoment_panel_change D hρ.1 b hf hp hp₁ hu σ (τ x) hσ hc hx.1 hpp hx.2.1 hx.2.2
    A (G x) E (hG' x) hE hNames hFresh hhOff
  exact e

end
end SKSharp.Heat.Sites
