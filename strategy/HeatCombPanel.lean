module
public import PlacementCombPrune
public import HeatTwoInside
public import HeatGridSupported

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

abbrev historyTree (a b : O) (p : Level) (bs : Observations (Name O)) :=
  combTree (Sum.inl a) (Sum.inl b) p bs

structure CombPanel (a b : O) (p q : Level) (bs : Observations (Name O))
    (l₀ : List (Name O × ClockLevel)) (I : Labels) : Prop where
  names : (historyTree a b p bs).labels=(emptyNames O).val
  unique : (p :: bs.map Prod.fst).Nodup
  root : q∉(historyTree a b p bs).forkNodes
  root_top : q≠1
  top : (1:Level)∉(historyTree a b p bs).forkNodes
  fresh : Unused q (historyTree a b p bs) l₀
  tags_eq : l₀.map Prod.fst=tags marks I
  slots_top : ∀ z∈l₀,z.2≠1

variable (H : CombPanel a₀ b₀ p q bs l₀ I)

include H

theorem CombPanel.label_sum :
    (↑(l₀.map Prod.fst) : Multiset (Name O)) + (historyTree a₀ b₀ p bs).labels = (active I).val := by
  rw [H.names,H.tags_eq]
  exact tags_labels _

theorem CombPanel.route_labels (hr : R∈routes q l₀ (historyTree a₀ b₀ p bs)) :
    R.tree.labels=(active I).val := (route_names hr).trans H.label_sum

omit H [Fintype O] in
theorem history_pivot : p ∈ (historyTree a₀ b₀ p bs).forkNodes := (comb_forks _).mpr (.inr rfl)

theorem CombPanel.route_top (hr : R∈routes q l₀ (historyTree a₀ b₀ p bs)) :
    (1:Level)∉R.freeSlots := by
  intro h
  obtain ⟨z,hz,he⟩ := List.mem_map.mp ((freeSlots_sub hr).subset h)
  exact H.slots_top _ hz he

theorem CombPanel.frame (hr : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (ho : StrictAt (σ q) (R.tree.retimeClocks σ)) :
    ∃ (S : Spine (Name O)) (k : ℕ) (T : Fin k → CompactTree (Name O)),
      Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T := by
  refine comb_frame H.fresh hr (H.label_sum.symm ▸ (active I).nodup) ?_ ho
  rw [comb_clocks,Multiset.add_comm,Multiset.cons_add,zero_add]
  exact H.unique

theorem CombPanel.prune (hr : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T) :
    S.trimSide (fun z => z∈emptyNames O) = comb bs ∧
      (CompactTree.fork p (indexedForest T)).trimKeep (fun z => z∈emptyNames O) =
      some (scalarPairTree (Sum.inl a₀) (Sum.inl b₀) p) := by
  refine hf.prune_comb (List.nodup_cons.mp H.unique).1 hr ?_ ?_
  · rw [show (combTree (.inl a₀) (.inl b₀) p bs).labels=_ from H.names]
    exact fun _ hz => hz
  intro z hz
  apply avoids_old I
  rw [← H.tags_eq]
  exact List.mem_map_of_mem hz

end
end SKSharp.Heat.Sites
