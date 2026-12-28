module
public import HeatTwoBoxSupport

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

theorem frame_slot (hf : Frame R.tree p A a b S T) (hi : Inside T i r) :
    internalTime (T r) i ∈ (T r).forkNodes := by
  have hn := hf.names
  rw [hf.plug] at hn
  exact hi.mem (Cubic.forest_nodup hn)

set_option maxHeartbeats 2100000 in
theorem pairMovement_factor [Fintype O] (hN : 2≤D.N) (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D) (hab : a₀≠b₀)
    (hf : Frame R.tree p A a b S T) (hp : p∈A.forkNodes)
    (hNames : R.tree.labels=(active {i,j}).val) (h : BothInside T i j r s) (hr : r<s)
    (ht : ∀ q, q∉A.forkNodes → σ q=τ q) (hpp : σ p ≤ p')
    (hG : SideTest D (S.retimeClocks σ) G) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let L := placementClock D clock mass
    let u := internalTime (T r) i
    let v := internalTime (T s) j
    let l := slotLower (T r) τ u p'
    let z := slotUpper (T r) τ u
    let c := slotLower (T s) τ v p'
    let d := slotUpper (T s) τ v
    let V := integrateSlots (freeMeasure D) (pairMovement D hρ.1 Q a₀ b₀ G R i j p p') [v,u] σ
    V=0 ∨ l≤z ∧ c≤d ∧ p'≤l ∧ p'≤c ∧ (S.retimeClocks σ).ordered 0 ∧ (S.retimeClocks σ).sideOrdered ∧ (S.retimeClocks σ).cut 0 ≤ σ p ∧
      ∃ F, Rectangle L L (panelCap Q {i,j} R (T r) (T s)) F ∧
        V = bothLater hN hρ.1 (freeMeasure D) (σ p) p' l z c d F (rawPrefixRead D (S.retimeClocks σ) G) := by
  intro Q E u v l z c d V
  have hu := frame_slot hf h.left
  have hv := frame_slot hf h.right
  obtain ⟨L,M,N,he,hs⟩ := hf.separate hr hu hv
  have huv : u≠v := fun e => hs.tv (show v∈(T r).forkNodes from e ▸ (show u∈_ from hu))
  by_cases ho : pairOpen R.tree σ p p' u v
  · obtain ⟨hS,hsid,hcut⟩ := ho.order hf hp hs
    obtain ⟨x,y,h₁,h₂⟩ := ho
    obtain ⟨hl,hc,hord⟩ := hf.fixed_box hp ht he hs h₂
    have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D clock).2.1 mass
    refine Or.inr ⟨hl.ordered,hc.ordered,window_after hs.ut hl,window_after hs.vu hc,hS,hsid,hcut,
      boxCoefficient D Q a₀ b₀ R i j (Function.update σ p p') u v l z c d,?_,?_⟩
    · exact panelCoefficient_rectangle D hn hρ clock mass a₀ b₀ hab _ R _ he hs hNames hl.ordered hc.ordered hord
    exact pairMovement_box D hN hρ.1 hν Q a₀ b₀ hf hp hpp G hG h rfl rfl he huv hs h₁ h₂ hl hc
  exact Or.inl (pairMovement_zero D hρ.1 Q huv hs.pu hs.pv ho)

end
end SKSharp.Heat.Sites
