module
public import UQPanelFrame
public import UQExteriorSpan

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {O : Type} {k n : ℕ}
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {a b : Name O}
  {A : CompactTree (Name O)} {R : Route (Name O)} {i j : ℕ} {r s : Fin k} {x y : Name O}
  {p p' : Level}

theorem pairMovement_exterior_energy_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p ∈ A.forkNodes)
    (σ : Times) (hpp : σ p≤p') (G : (O → Configuration D.N) → ℝ)
    (hG : SideTest D (S.retimeClocks σ) G) {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ v, |G v| ≤ L)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y)
    {K B₁ B₂ : ℝ} (hK : 0 ≤ K)
    (hBound : |panelCoefficient D Q a₀ b₀ {i,j} R (Function.update σ p p')| ≤ K)
    (hEarly₁ : σ (exteriorDeparture 0 S x) ≤ σ p →
      (∫ u, (terminalIncrement D (σ p) p' u)^2 ∂Path.branchLaw D (σ (exteriorDeparture 0 S x))) ≤ B₁)
    (hEarly₂ : σ (exteriorDeparture 0 S y) ≤ σ p →
      (∫ u, (terminalIncrement D (σ p) p' u)^2 ∂Path.branchLaw D (σ (exteriorDeparture 0 S y))) ≤ B₂) :
    |pairMovement D ht Q a₀ b₀ G R i j p p' σ| ≤ K*L*√B₁*√B₂ := by
  rw [pairMovement_exterior_eq D hN ht Q a₀ b₀ hf hp σ hpp G hG hL hrs he hl]
  unfold commonPairCoefficient
  dsimp only
  split_ifs with h
  · let U := S.retimeClocks σ
    let B (m : Fin k) := (T m).retimeClocks σ
    have hfwd : (physicalFork U (σ p) B).forward 0 := by
      unfold U B
      rw [← frame_current_retime hf σ]
      exact Sites.forward 0 _ (Deletion.from_strict h.1.2)
    have hO := (clockOrdered_plug U 0 (.fork (σ p) (indexedForest B))).mp hfwd
    have hCut : U.cut 0 ≤ σ p := hO.2.2.1
    have hn : (physicalFork U (σ p) B).labels.Nodup := by
      unfold U B
      rw [← frame_current_retime hf σ,CompactTree.retime_labels]
      exact hf.names
    have hx := (he.retime σ).exterior_unique hn
    have hy := (hl.retime σ).exterior_unique hn
    have hxEq : exteriorDeparture 0 U x = σ (exteriorDeparture 0 S x) :=
      exteriorDeparture_retime S σ 0 0 x he.exterior
    have hyEq : exteriorDeparture 0 U y = σ (exteriorDeparture 0 S y) :=
      exteriorDeparture_retime S σ 0 0 y hl.exterior
    have hxq : exteriorDeparture 0 U x ≤ σ p := (exteriorDeparture_le_cut U hO.1 x).trans hCut
    have hyq : exteriorDeparture 0 U y ≤ σ p := (exteriorDeparture_le_cut U hO.1 y).trans hCut
    have hPhy := exteriorBothIncrement_price D hN ht U hO.2.1 0 x y hx hy (σ p) p'
      (fun ζ => G (old (sideSpin D U ζ))) hL₀ (fun ζ => hL (old (sideSpin D U ζ)))
    rw [hxEq,hyEq] at hPhy
    rw [hxEq] at hxq
    rw [hyEq] at hyq
    rw [abs_mul]
    refine (mul_le_mul hBound hPhy (abs_nonneg _) hK).trans ?_
    calc
      _ ≤ K*(L*√B₁*√B₂) := by
        apply mul_le_mul_of_nonneg_left _ hK
        gcongr
        · exact hEarly₁ hxq
        · exact hEarly₂ hyq
      _ = _ := by ring
  rw [zero_mul,abs_zero]
  positivity

theorem pairMovement_exterior_thermal_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p ∈ A.forkNodes)
    (σ : Times) (hpp : σ p≤p') (G : (O → Configuration D.N) → ℝ)
    (hG : SideTest D (S.retimeClocks σ) G) {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ v, |G v| ≤ L)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y)
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : |panelCoefficient D Q a₀ b₀ {i,j} R (Function.update σ p p')| ≤ K) :
    |pairMovement D ht Q a₀ b₀ G R i j p p' σ| ≤
      4*K*L*√(physicalThermalSquare D (σ (exteriorDeparture 0 S x)))*
        √(physicalThermalSquare D (σ (exteriorDeparture 0 S y))) := by
  have h := pairMovement_exterior_energy_price D hN ht Q a₀ b₀ hf hp σ hpp G hG hL₀ hL hrs he hl hK hBound
    (fun hx => terminalIncrement_earlier_thermal D hN ht hx hpp)
    (fun hy => terminalIncrement_earlier_thermal D hN ht hy hpp)
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    show √(4:ℝ) = 2 by norm_num]
  ring

theorem pairMovement_exterior_repeated_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p ∈ A.forkNodes)
    (σ : Times) (hpp : σ p≤p') (G : (O → Configuration D.N) → ℝ)
    (hG : SideTest D (S.retimeClocks σ) G) {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ v, |G v| ≤ L)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y)
    (hSame : exteriorDeparture 0 S x = exteriorDeparture 0 S y)
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : |panelCoefficient D Q a₀ b₀ {i,j} R (Function.update σ p p')| ≤ K) :
    let z := σ (exteriorDeparture 0 S x)
    |pairMovement D ht Q a₀ b₀ G R i j p p' σ| ≤
      K*L*(exteriorEnergyClock D hN ht z).measure.real (Ioc (σ p) p') := by
  intro z
  let B := (exteriorEnergyClock D hN ht z).measure.real (Ioc (σ p) p')
  have h₁ (hq : σ (exteriorDeparture 0 S x) ≤ σ p) :
      (∫ u, (terminalIncrement D (σ p) p' u)^2 ∂Path.branchLaw D (σ (exteriorDeparture 0 S x))) ≤ B :=
    (exteriorEnergyClock_Ioc D hN ht hq hpp).ge
  have h₂ (hq : σ (exteriorDeparture 0 S y) ≤ σ p) :
      (∫ u, (terminalIncrement D (σ p) p' u)^2 ∂Path.branchLaw D (σ (exteriorDeparture 0 S y))) ≤ B := by
    rw [← hSame] at hq ⊢
    exact h₁ hq
  refine (pairMovement_exterior_energy_price D hN ht Q a₀ b₀ hf hp σ hpp G hG hL₀ hL
    hrs he hl hK hBound h₁ h₂).trans_eq ?_
  rw [mul_assoc (K*L),← pow_two,Real.sq_sqrt (show 0 ≤ B from measureReal_nonneg)]

end
end SKSharp.Heat.Sites
