module
public import HeatTwoBoxes

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

variable {Z : Type*} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {H : Z → Point D → ℝ} {C E P ε : ℝ} {B : Set Level}
  {γ : Z → Times} {g : Z → (O → Configuration D.N) → ℝ} {t : Z → Level}

theorem bothLater_band (hN : 2≤D.N) (ht : 0<D.ρ) (hB : ∀ q, p'≤q → q∈B)
    (hl : p'≤l) (hc : p'≤c) (F : Level → Level → ℝ) (W : Point D → ℝ) :
    bothLater hN ht (freeMeasure D) p p' l z c d F W =
      bothLater hN ht ((freeMeasure D).restrict B) p p' l z c d F W := by
  have h₁ : Ioc l z ⊆ B := fun x hx => hB _ (hl.trans hx.1.le)
  have h₂ : Ioc c d ⊆ B := fun y hy => hB _ (hc.trans hy.1.le)
  unfold bothLater
  rw [Measure.restrict_restrict_of_subset h₁,Measure.restrict_restrict_of_subset h₂]

theorem pairMovement_inner_price [Fintype O] (hN : 2≤D.N) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (hab : a₀≠b₀)
    (hf : Frame R.tree p A a b S T) (hp : p∈A.forkNodes)
    (hNames : R.tree.labels=(active {i,j}).val) (hi : BothInside T i j r s) (hr : r<s)
    (h : Weight (law D) χ H C E) (hχ : χ.real univ ≤ 1) (hP : 1≤P) (hε : 0<ε)
    (ht : Endpoint χ t P)
    (hγ : ∀ᵐ x ∂χ, (∀ q, q∉A.forkNodes → γ x q=τ q) ∧ γ x p ≤ t x ∧
      (∀ q, t x≤q → q∈B) ∧ SideTest D (S.retimeClocks (γ x)) (g x) ∧
      StronglyMeasurable[past D (γ x p)] (H x) ∧
      ((S.retimeClocks (γ x)).ordered 0 → (S.retimeClocks (γ x)).sideOrdered →
        (S.retimeClocks (γ x)).cut 0 ≤ γ x p →
        ∀ᵐ ω ∂law D, |rawPrefixRead D (S.retimeClocks (γ x)) (g x) ω| ≤ H x ω)) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let u := internalTime (T r) i
    let v := internalTime (T s) j
    Majorant χ (fun x => |integrateSlots (freeMeasure D)
      (pairMovement D hρ.1 Q a₀ b₀ (g x) R i j p (t x)) [v,u] (γ x)|)
        (192 * panelCap Q {i,j} R (T r) (T s) * payment C E P (∫ q in B, scoreRate D q ∂freeMeasure D) ε) := by
  intro Q u v
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  apply bothLater_price hN hρ.1 (ν:=(freeMeasure D).restrict B) Measure.restrict_le_self h hχ
    (placementClock_mass D clock mass) (placementClock_continuous D clock mass) hP hε
    (slotLower_endpoint ht (T r) τ u) (r:=fun _ => slotUpper (T r) τ u) (Or.inl ⟨_,rfl⟩)
    (slotLower_endpoint ht (T s) τ v) (d:=fun _ => slotUpper (T s) τ v) (Or.inl ⟨_,rfl⟩)
    (p:=fun x => γ x p) (p':=t) (hγ.mono fun _ hx => ⟨hx.2.1,hx.2.2.2.2.1⟩)
    (panelCap_nonneg ..)
  filter_upwards [hγ] with x hx
  obtain ⟨ha,he,hB,hG,_,hW⟩ := hx
  rcases pairMovement_factor D hN hn hρ clock mass hab hf hp hNames hi hr ha he hG with
    hz|⟨hl,hc,hl',hc',ho,hsid,hcut,F,hF,hV⟩
  · exact Or.inl hz
  obtain ⟨M,_,hm⟩ := finite_bound (g x)
  refine Or.inr ⟨hl,hc,F,(fun ω => rawPrefixRead D (S.retimeClocks (γ x)) (g x) ω),M,hF,
    (rawPrefixRead_measurable D _ _).comp (measurable_sample D),?_,hW ho hsid hcut,
    hV.trans (bothLater_band D hN hρ.1 hB hl' hc' _ _)⟩
  intro ω
  simpa only [Real.norm_eq_abs] using rawPrefixRead_bound D (S.retimeClocks (γ x)) (g x)
    (fun y => (Real.norm_eq_abs _).trans_le (hm y)) ω

end
end SKSharp.Heat.Sites
