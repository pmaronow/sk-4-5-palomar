module
public import HeatCombPrefix
public import HeatTwoRootPrice
public import HeatTwoBoxPrice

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

variable {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {g : Z → (O → Configuration D.N) → ℝ} {t : Z → Level} {γ : Z × Times → Times}
    {q : Level} {l₀ : List (Name O × ClockLevel)} {C K : ℝ}

variable {Ξ : Z → Times}

variable [Fintype O] {bs : Observations (Name O)} {I : Labels}

variable {U : Finset O}

variable {H : Z → Point D → ℝ} {J E P ε : ℝ} {B : Set Level}

theorem pairMovement_inner_comb (hN : 2≤D.N) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (hab : a₀≠b₀)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hi : BothInside T i j r s) (hr : r<s)
    (h : Weight (law D) χ H J E) (hχ : χ.real univ ≤ 1) (hP : 1≤P) (hε : 0<ε)
    (ht : Endpoint χ t P)
    (hγ : ∀ᵐ x ∂χ, Ξ x p ≤ t x ∧ (∀ q, t x≤q → q∈B) ∧ PriorTest a₀ b₀ U (g x) ∧
      StronglyMeasurable[past D (Ξ x p)] (H x) ∧
      (∀ᵐ ω ∂law D, |rawPrefixRead D ((comb bs).retimeClocks (Ξ x)) (g x) ω| ≤ H x ω))
    (σ : Times) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let u := internalTime (T r) i
    let v := internalTime (T s) j
    Majorant χ (fun x => |integrateSlots (freeMeasure D)
      (pairMovement D hρ.1 Q a₀ b₀ (g x) R i j p (t x)) [v,u]
        (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ)|)
        (192 * panelCap Q {i,j} R (T r) (T s) * payment J E P (∫ q in B, scoreRate D q ∂freeMeasure D) ε) := by
  let A := historyTree a₀ b₀ p bs
  let γ (x : Z) := rootPanelAt q A (Ξ x) σ
  let γ₀ := Function.update (Function.update σ q 0) 1 1
  have hp : p∈A.forkNodes := history_pivot
  apply pairMovement_inner_price D hN hn hρ clock mass hab hf hp (H₀.route_labels hR) hi hr h hχ hP hε ht
    (τ:=γ₀) (γ:=γ)
  filter_upwards [hγ] with x hx
  obtain ⟨he,hB,hG,hH,hW⟩ := hx
  have hq : γ x p=Ξ x p := panelAt_of_mem A _ _ hp
  refine ⟨fun m hm => panelAt_of_nmem A _ _ hm,hq.trans_le he,hB,
    hG.side D (H₀.exterior D hf hG _),by rw [hq]; exact hH,?_⟩
  intro _ hs _
  have h₁ := H₀.read D hρ.1 hR hf hG hs
  have h₂ : (comb bs).retimeClocks (γ x)=(comb bs).retimeClocks (Ξ x) :=
    prior_retime (fun m hm => panelAt_of_mem A _ _ ((comb_forks m).mpr (.inl hm)))
  rw [h₂] at h₁
  filter_upwards [h₁,hW] with ω hω hw
  rwa [hω]

end
end SKSharp.Heat.Sites
