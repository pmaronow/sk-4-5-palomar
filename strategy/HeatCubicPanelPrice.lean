module
public import HeatCubicArmSum

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic
open SKSharp.Heat.Placement SKSharp.Moving MarkedNames Cavity

variable {O : Type} [Fintype O] (D : Trial) {n k : ℕ}

def panelArmCharge (V : CompactTree (Name O)) (B : Fin k → CompactTree (Name O)) (A : Labels)
    (j : Fin k) : ℝ :=
  let L := armPairSet B A (fun i => mark i false) (fun i => mark i true) j
  ∑ i ∈ L,productReplicaPower D (2*L.card) V i

def panelSubsetBudget (V : CompactTree (Name O)) (B : Fin k → CompactTree (Name O)) (A : Labels)
    (K : Finset (Fin k)) (C b h : ℝ) : ℝ :=
  let l (i : ℕ) : Name O := mark i false
  let r (i : ℕ) : Name O := mark i true
  let J := usedChildren B A l r
  let d (j : Fin k) := (armPairSet B A l r j).card
  if he : 2≤K.card then
    let ij := twoChanges K he
    ((C*b^(exteriorPairSet B A l r).card)*remainingIncrementCap J K ij.1 ij.2 b d)*h*
      (Real.sqrt (panelArmCharge D V B A ij.1)*Real.sqrt (panelArmCharge D V B A ij.2))
  else 0

def panelMovementBudget (V : CompactTree (Name O)) (B : Fin k → CompactTree (Name O)) (A : Labels)
    (C b h : ℝ) : ℝ :=
  ∑ K ∈ (usedChildren B A (fun i => mark i false) (fun i => mark i true)).powerset with 2≤K.card,
    panelSubsetBudget D V B A K C b h

set_option maxHeartbeats 2000000 in
theorem panel_truncated_movement_majorant (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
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
    (τ : ℝ → Times) (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x w,|G x w|≤C₀)
    (E : Finset (Name O)) (hE : ∀ z∈E,z∈T.labels ∧ z≠a ∧ z≠c)
    (hG' : ∀ (x : ℝ) (u v : Name O → Configuration D.N),(∀ z∈E,u z=v z) → G x (old u)=G x (old v))
    {l r s h : ℝ} (hlr : l≤r) (hh : 0≤h) {χ : Measure ℝ} [IsFiniteMeasure χ]
    (hχ : χ≤volume.restrict (Ioc l r))
    (hSupport : ∀ᵐ x ∂χ, (∀ q∉T.forkNodes,τ x q=σ q) ∧ τ x p=level (x+s) ∧
      (V.retimeClocks (τ x)).orderedForks ∧
      (V.retimeClocks (Function.update (τ x) p (level (x+s+h)))).orderedForks)
    (hClockTop : ∀ᵐ x ∂χ,τ x 1=1)
    (hOff : ∀ᵐ x ∂χ,∀ i∈A,τ x (V.sharedLevel (mark i false) (mark i true))≠τ x p ∧
      τ x (V.sharedLevel (mark i false) (mark i true))≠level (x+s+h)) :
    Majorant χ (fun x => |truncatedProductMoment D hρ.1 b (G x) A
      (V.retimeClocks (Function.update (τ x) p (level (x+s+h))))-
      truncatedProductMoment D hρ.1 b (G x) A (V.retimeClocks (τ x))|)
      (panelMovementBudget D (V.retimeClocks τ₀) (fun i => (B i).retimeClocks σ) A C₀ b h) := by
  let U₀ := U.retimeClocks σ
  let W (x : ℝ) := U₀.concat (S.retimeClocks (τ x))
  let C (i : Fin k) := (B i).retimeClocks σ
  let f (i : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)
  let left (i : ℕ) : Name O := mark i false
  let right (i : ℕ) : Name O := mark i true
  let J := usedChildren C A left right
  let F (K : Finset (Fin k)) (x : ℝ) := forkIncrementSum D (W x) C (armProduct D (W x) C A left right f)
      (exteriorProduct D (W x) C A left right f (G x ∘ old)) J K (level (x+s)) (level (x+s+h))
  let L := J.powerset.filter (fun K => 2≤K.card)
  let Q (K : Finset (Fin k)) := panelSubsetBudget D (V.retimeClocks τ₀) C A K C₀ b h
  have hF (K : Finset (Fin k)) (hK : K∈L) : Majorant χ (fun x => |F K x|) (Q K) := by
    obtain ⟨hSub,hCard⟩ := Finset.mem_filter.mp hK
    let ij := twoChanges K hCard
    obtain ⟨hi,hj,hne⟩ := twoChanges_spec K hCard
    unfold Q panelSubsetBudget
    rw [dite_eq_left hCard]
    exact panel_single_increment_price D hn hN hρ clock hν hb hC₀ hf hp hu hs σ τ₀ hσ hτ₀ h₀ hRef A hA hFresh hOff₀
      τ G hG hlr hh hχ hSupport K (i := ij.1) (j := ij.2) hi hj hne (Finset.mem_powerset.mp hSub)
  apply abs_sum_majorant χ L F Q hF
  filter_upwards [hSupport,hClockTop,hOff] with x hx hc hhOff
  have hpp : τ x p≤level (x+s+h) := hx.2.1 ▸ level_mono (le_add_of_nonneg_right hh)
  have hNames (i : ℕ) (hi : i∈A) : mark i false∈V.labels ∧ mark i true∈V.labels :=
    ⟨hA ▸ (active_mark A i false).mpr hi,hA ▸ (active_mark A i true).mpr hi⟩
  have e := truncatedProductMoment_panel_change D hρ.1 b hf hp hp₁ hu σ (τ x) hσ hc hx.1 hpp hx.2.2.1 hx.2.2.2
    A (G x) E (hG' x) hE hNames hFresh hhOff
  exact e.trans (by rw [hx.2.1]; try rfl)

end
end SKSharp.Heat.Sites
