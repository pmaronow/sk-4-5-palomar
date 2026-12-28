module
public import HeatCubicTemplateEnergy

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {I : Type}

def remainingIncrementCap (B J : Finset I) (i j : I) (τ : ℝ) (d : I→ℕ) : ℝ :=
  (2:ℝ)^((J.erase i).erase j).card*τ^((∑ a ∈ (J.erase i).erase j,d a)+(∑ a ∈ B\J,d a))

theorem remainingIncrementCap_nonneg (B J : Finset I) (i j : I) (τ : ℝ) (hτ : 0≤τ) (d : I → ℕ) :
    0≤remainingIncrementCap B J i j τ d := by unfold remainingIncrementCap; positivity

theorem remainingIncrement_abs_cap {Ω : Type*} (B J : Finset I) (i j : I) (V U : I → Ω → ℝ)
    (z : Ω) (d : I → ℕ) {τ : ℝ} (hτ : 0≤τ) (hV : ∀ a,|V a z|≤τ^d a) (hU : ∀ a,|U a z|≤τ^d a) :
    |remainingIncrement B J i j V U z|≤remainingIncrementCap B J i j τ d :=
  remainingIncrement_abs_bound B J i j V U z d hτ hV hU

end
end SKSharp.Heat.Cubic

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Heat.Cubic
open SKSharp.Heat.Placement SKSharp.Moving MarkedNames Cavity

variable {O : Type} [Fintype O] (D : Trial) {n k : ℕ}

set_option maxHeartbeats 1900000 in
theorem panel_single_increment_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    {b C₀ : ℝ} (hb : 0≤b) (hC₀ : 0≤C₀)
    {V T : CompactTree (Name O)} {p : ClockLevel} {a c : Name O}
    {U S : Spine (Name O)} {B : Fin k → CompactTree (Name O)} (hf : Frame V p T a c (U.concat S) B)
    (hp : p∈T.forkNodes) (hu : U.avoidsWindow ↑T.forkNodes) (hs : stem S ⊆ ↑T.forkNodes)
    (σ τ₀ : Times) (hσ : σ 1=1) (hτ₀ : τ₀ 1=1) (h₀ : ∀ q∉T.forkNodes,τ₀ q=σ q)
    (hRef : (V.retimeClocks τ₀).orderedForks)
    (A : Labels) (hA : V.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,V.sharedLevel (mark i false) (mark i true)∉T.forkNodes)
    (hOff₀ : ∀ i∈A,τ₀ (V.sharedLevel (mark i false) (mark i true))≠τ₀ p)
    (τ : ℝ → Times) (G : ℝ → (O → Configuration D.N) → ℝ)
    (hG : ∀ x w,|G x w|≤C₀)
    {l r s h : ℝ} (hlr : l≤r) (hh : 0≤h) {χ : Measure ℝ} [IsFiniteMeasure χ]
    (hχ : χ≤volume.restrict (Ioc l r))
    (hSupport : ∀ᵐ x ∂χ, (∀ q∉T.forkNodes,τ x q=σ q) ∧ τ x p=level (x+s) ∧
      (V.retimeClocks (τ x)).orderedForks ∧
      (V.retimeClocks (Function.update (τ x) p (level (x+s+h)))).orderedForks)
    (K : Finset (Fin k)) {i j : Fin k} (hi : i∈K) (hj : j∈K) (hne : i≠j)
    (hK : K⊆usedChildren (fun l => (B l).retimeClocks σ) A (fun r => mark r false) (fun r => mark r true)) :
    let U₀ := U.retimeClocks σ
    let W (x : ℝ) := U₀.concat (S.retimeClocks (τ x))
    let C (i : Fin k) := (B i).retimeClocks σ
    let f (i : ℕ) (x y : Configuration D.N) := SKUpper.clip b (sitePairPayoff D (V.retimeClocks σ) i x y)
    let left (i : ℕ) : Name O := mark i false
    let right (i : ℕ) : Name O := mark i true
    let J := usedChildren C A left right
    let d (i : Fin k) := (armPairSet C A left right i).card
    let M (i : Fin k) := ∑ r ∈ armPairSet C A left right i,productReplicaPower D (2*d i) (V.retimeClocks τ₀) r
    let C₁ := C₀*b^(exteriorPairSet C A left right).card
    let C₂ := remainingIncrementCap J K i j b d
    Majorant χ (fun x => |forkIncrementSum D (W x) C (armProduct D (W x) C A left right f)
      (exteriorProduct D (W x) C A left right f (G x ∘ old)) J K (level (x+s)) (level (x+s+h))|)
      ((C₁*C₂)*h*(Real.sqrt (M i)*Real.sqrt (M j))) := by
  intro U₀ W C f left right J d M C₁ C₂
  let R (x : ℝ) := S.retimeClocks (τ x)
  let H (x : ℝ) := exteriorProduct D (W x) C A left right f (G x ∘ old)
  have hW₀ := physical_frame_order (U₀.concat (S.retimeClocks τ₀)) (τ₀ p) C (hf.retime hu h₀ ▸ hRef)
  have hPref₀ := U₀.prefix_order_cut _ hW₀.1
  have hM (j : Fin k) (hj : j∈J) := panel_prefixArmEnergy_le D hn hN hρ clock hν b hb hf hp hu hs σ τ₀
    hσ hτ₀ h₀ hRef A hA hFresh hOff₀ j hj
  have hMx (j : Fin k) (hj : j∈J) :
      sideArmEnergy D (C j) (armProduct D U₀ C A left right f j) (trialSideMass D U₀) (τ₀ p)≤M j := hM j hj
  have hG' (i : ℕ) (hi : i∈A) (z : Bool) : mark i z ∈ V.labels := hA ▸ (active_mark A i z).mpr hi
  have hPref (j : Fin k) (_ : j∈K) (i : ℕ) (hi : i∈armPairSet C A left right j) :
      (activeChild C (left i)=some j ∨ left i∈U₀.labels) ∧ (activeChild C (right i)=some j ∨ right i∈U₀.labels) := by
    obtain ⟨hA',hJ'⟩ := Finset.mem_filter.mp hi
    exact Frame.retimed_pairChild_prefix V T U S B hf hp hs σ (hG' i hA' false) (hG' i hA' true) (hFresh i hA') j hJ'
  have hT (i : ℕ) (_ : i∈A) (x y : Configuration D.N) : |f i x y|≤b := clip_abs_bound hb
  apply forkIncrementSum_prefix_slide D U₀ R hPref₀.1 (hPref₀.2.trans hW₀.2.1) C A left right f H J K
    hi hj hne hPref (hW₀.2.2 i) (hW₀.2.2 j) (C := C₁) (E := C₂)
    (by dsimp only [C₁]; positivity) (remainingIncrementCap_nonneg J K i j b hb d) hlr hh hχ
    ?_ ?_ ?_ (hMx i (hK hi)) (hMx j (hK hj))
  · filter_upwards [hSupport] with x hx
    obtain ⟨he,he'⟩ := hf.retime_moving_pair hp hu σ (τ x) hx.1 (level (x+s+h))
    have hW := physical_frame_order (W x) (level (x+s)) C (by rw [←hx.2.1,←he]; exact hx.2.2.1)
    have hW' := physical_frame_order (W x) (level (x+s+h)) C (he' ▸ hx.2.2.2)
    refine ⟨hW.1,?_,(U₀.prefix_order_cut _ hW.1).2.trans hW.2.1,fun j => ⟨hW.2.2 j,hW'.2.2 j⟩⟩
    have hN' : ((W x).plug (.fork (τ x p) (indexedForest C))).labels.Nodup := by
      rw [←he,CompactTree.retime_labels]
      exact hf.names
    rw [Spine.plug_labels,Multiset.nodup_add] at hN'
    exact hN'.1
  · exact .of_forall fun x ζ => exteriorProduct_abs_bound D (W x) C A left right f (G x ∘ old)
      hC₀ (fun z => hG x (old z)) hb hT ζ
  · exact .of_forall fun x ζ => .of_forall fun ω =>
      remainingIncrement_abs_cap J K i j
        (fun j => compactArm D (level (x+s+h)) (C j) (armProduct D (W x) C A left right f j ζ))
        (fun j => compactArm D (level (x+s)) (C j) (armProduct D (W x) C A left right f j ζ)) ω d hb
        (fun j => projectedArmProduct_abs_bound D (W x) C A left right f hb hT j ζ _ ω)
        (fun j => projectedArmProduct_abs_bound D (W x) C A left right f hb hT j ζ _ ω)

end
end SKSharp.Heat.Sites
