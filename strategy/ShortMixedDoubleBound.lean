module
public import ShortMixedDoublePath
public import PlacementComb

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity Thermal SKSharp.Scalar

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O] {n : ℕ}

def twiceRetainedTerm (D : Trial) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D)
    (p : Level) (S : Spine (Name O)) (a b : O) (G : (O → Configuration D.N) → ℝ) (i j : ℕ) : ℝ :=
  let Q := ofTrial D hn hρ clock
  (Q.alpha^2/8)*gatedProductRun D hρ.1 Q G (pair a b) {i,j} p
    [pairClockGate i true,pairClockGate j true] (S.plug (scalarPairTree (.inl a) (.inl b) p)) (marks i++marks j)

theorem twiceRetainedTerm_price (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (p : Level) (hp₀ : 0<p) (hp₁ : p<1)
    (hν : freeMeasure D {p}=0) (S : Spine (Name O)) (hS : S.ordered 0) (hSides : S.sideOrdered)
    (hClock : S.excludesClock p) (a b : O) (hab : a≠b)
    (ho : (S.plug (scalarPairTree (.inl a) (.inl b) p)).orderedForks)
    (hOld : (S.plug (scalarPairTree (.inl a) (.inl b) p)).labels=(active (O := O) ∅).val)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0≤C) (hGb : ∀ z,‖G z‖≤C)
    (R : Finset O) (hG : ∀ f g, (∀ o∈R, f o=g o) → G f=G g) (hR : ∀ o∈R, Sum.inl o∈S.labels)
    (i j : ℕ) (hij : i≠j) :
    let ν := freeMeasure D
    let Q := ofTrial D hn hρ clock
    let k := (4/(scalarSpeed D)^2)*curvature (scalarSpeed D) (imageProfile D) (varianceMap D p)
    let I := ∫ ω, rawPrefixRead D S G ω*(centeredSelf D p ω)^2 ∂Path.law D
    let V := ∫ ω, rawPrefixRead D S (fun x => |G x|) ω*Energy.drawThermal D p ω ∂Path.law D
    |twiceRetainedTerm D hn hρ clock p S a b G i j| ≤
      (Q.alpha^2/8)*(|k| * |I|+
        compactRunEnvelope (1+(‖D.s‖+ν.real univ)+ν.real univ) (cumulantBound ({i,j}:Labels)*V) 4 3) := by
  intro ν Q k I V
  let P : CompactForest (Name O) := .cons (.twig (.inl a)) (.cons (.twig (.inl b)) .nil)
  let T := scalarPairTree (Sum.inl a : Name O) (.inl b) p
  have hP : CompactTree.forestAfter p P := ⟨trivial,trivial,trivial⟩
  have hCut : S.cut 0≤p := (S.cut_lt_of_strict_plug_fork 0 p P ho (fun _ => hp₀)).le
  have hr (z : O → Bool) : |pair a b z|≤1 := by cases h : z a <;> cases h' : z b <;> norm_num [pair,h,h']
  have h := twiceRetained_product_price D hρ.1 Q p hp₁ hν S hS hClock hCut P hP ho hOld G hC hGb R hG hR
    (pair a b) hr i j hij
  let L := gatedProductRun D hρ.1 Q G (pair a b) {i,j} p
    [pairClockGate i true,pairClockGate j true] (S.plug T) (marks i++marks j)
  let B := compactRunEnvelope (1+(‖D.s‖+ν.real univ)+ν.real univ) (cumulantBound ({i,j}:Labels)*V) 4 3
  change |L-twicePrefixPredictor D hρ.1 p S G*twiceScalarRun D Q p (S.plug T) (pair a b) i j| ≤
    compactRunEnvelope (1+(‖D.s‖+ν.real univ)+ν.real univ)
      (cumulantBound ({i,j}:Labels)*twicePrefixThermal D hρ.1 p S G) 4 3 at h
  have hQuad : twiceScalarRun D Q p (S.plug T) (pair a b) i j=k :=
    twiceScalarRun_actual_curvature D hn hN hρ clock mass p hp₀ hp₁ hν S hClock a b hab i j hij ho hOld
  rw [hQuad,twicePrefixPredictor_path D hρ.1 p S hSides G,twicePrefixThermal_path D hρ.1 p S hSides G] at h
  have hSep : |L-I*k|≤B := h
  have hL : |L|≤|k| * |I|+B := by
    have he : L=(L-I*k)+I*k := by ring
    nth_rw 1 [he]
    rw [mul_comm |k| |I|,← abs_mul,add_comm]
    exact (abs_add_le _ _).trans (add_le_add_right hSep _)
  change |(Q.alpha^2/8)*L|≤_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤Q.alpha^2/8)]
  exact mul_le_mul_of_nonneg_left hL (by positivity)

end
end SKSharp.Heat.Sites
