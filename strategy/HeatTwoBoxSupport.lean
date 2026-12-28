module
public import HeatTwoPanel
public import EnergySpineEndpoint
public import PlacementFixedBox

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

def pairOpen (V : CompactTree (Name O)) (σ : Times) (p p' u v : Level) :=
  ∃ x y, StrictAt 0 (V.retimeClocks (pairTimes σ u v x y)) ∧
    StrictAt 0 (V.retimeClocks (pairTimes (Function.update σ p p') u v x y))

theorem pairOpen.order (hf : Frame V p A a b S T) (hp : p∈A.forkNodes)
    (hs : SplitSlots u v p S L M N (T r) (T s)) (h : pairOpen V σ p p' u v) :
    (S.retimeClocks σ).ordered 0 ∧ (S.retimeClocks σ).sideOrdered ∧ (S.retimeClocks σ).cut 0≤σ p := by
  obtain ⟨x,y,hx,_⟩ := h
  have ho := hx.2
  rw [(hf.pair_move hp hs.fixed hs.pu hs.pv σ x y p').1] at ho
  have h := physical_frame_order _ _ _ ho
  have hc := (Spine.clockOrdered_plug _ 0 _).mp (forward 0 _ (Deletion.from_strict ho))
  exact ⟨h.1,hc.2.1,h.2.1⟩

theorem pairMovement_zero (ht : 0<D.ρ) (Q : CompactRow n)
    (huv : u≠v) (hpu : p≠u) (hpv : p≠v) (h : ¬pairOpen R.tree σ p p' u v) :
    integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ G R i j p p') [v,u] σ=0 := by
  simp only [integrateSlots]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [Function.update_comm huv.symm]
  change pairMovement _ _ _ _ _ _ _ _ _ _ _ (pairTimes σ u v x y)=0
  unfold pairMovement
  dsimp only
  rw [pairTimes.update hpu hpv]
  exact ite_eq_right (fun hh => h ⟨x,y,hh⟩)

theorem panelCap_nonneg (Q : CompactRow n) (I : Labels) (R : Route (Name O))
    (Y Z : CompactTree (Name O)) : 0≤panelCap Q I R Y Z := by
  have h : 0≤(R.draws.map Draw.coefficientCap).prod := by
    apply List.prod_nonneg
    intro t ht
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp ht
    cases d <;> simp only [Draw.coefficientCap] <;> positivity
  exact mul_nonneg (by positivity) (cumulantRectangleCap_nonneg
    (zero_le_one.trans (le_max_left _ _)) _)

end
end SKSharp.Heat.Sites
