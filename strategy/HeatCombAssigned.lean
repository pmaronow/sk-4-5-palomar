module
public import HeatCombPanel
public import HeatCubicPanelMotion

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

omit [Fintype O] in
theorem comb_prior_lt (ho : ((historyTree a₀ b₀ p bs).retimeClocks σ).orderedForks)
    (t : Level) (ht : t∈bs.map Prod.fst) : σ t < σ p := by
  induction bs with
  | nil => exact (List.not_mem_nil ht).elim
  | cons z bs ih =>
    obtain ⟨w,c,d⟩ := z
    simp only [historyTree,comb_cons,CompactTree.retimeClocks,CompactForest.retimeClocks,orderedForks,
      ordered_cons] at ho
    have h := ho.2.2.1
    rcases List.mem_cons.mp ht with rfl|ht
    · exact strict_node σ _ _ h ((comb_forks p).mpr (Or.inr rfl))
    exact ih h.2 ht

structure Assigned (a b : O) (p q : Level) (bs : Observations (Name O)) (σ : Times) : Prop where
  start : σ q=0
  top : σ 1=1
  before : σ p<1
  strict : StrictAt 0 ((historyTree a b p bs).retimeClocks σ)

omit [Fintype O] in
theorem Assigned.unique (h : Assigned a₀ b₀ p q bs σ)
    (u : Level) (hu : u∈insert 1 (historyTree a₀ b₀ p bs).forkNodes) (he : u≠p) : σ u≠σ p := by
  rcases Finset.mem_insert.mp hu with rfl|hu
  · rw [h.top]; exact h.before.ne'
  exact (comb_prior_lt h.strict.2 _ (((comb_forks u).mp hu).resolve_right he)).ne

omit [Fintype O] in
theorem Assigned.orders (h : Assigned a₀ b₀ p q bs σ) :
    StrictAt (σ q) ((historyTree a₀ b₀ p bs).retimeClocks σ) := by
  rw [h.start]; exact h.strict

theorem CombPanel.fresh_top (H : CombPanel a₀ b₀ p q bs l₀ I) : 1∉l₀.map Prod.snd := by
  intro hx
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hx
  exact H.slots_top _ hz he

end
end SKSharp.Heat.Sites
