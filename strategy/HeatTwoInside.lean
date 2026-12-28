module
public import HeatTwoProduct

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

open SKSharp.Scalar

abbrev Inside (T : Fin k → CompactTree (Name O)) (i : ℕ) (r : Fin k) :=
  Internal T (markLeft i) (markRight i) r

structure BothInside (T : Fin k → CompactTree (Name O)) (i j : ℕ) (r s : Fin k) : Prop where
  left : Inside T i r
  right : Inside T j s
  diff : r ≠ s

theorem BothInside.mark_mem (h : BothInside T i j r s) {m : ℕ} (hm : m∈({i,j}:Labels)) :
    ∃ u, Inside T m u := by
  rcases Finset.mem_insert.mp hm with rfl|hm
  · exact ⟨r,h.left⟩
  obtain rfl := Finset.mem_singleton.mp hm
  exact ⟨s,h.right⟩

theorem BothInside.used (h : BothInside T i j r s) (hT : (forestLabels (indexedForest T)).Nodup) :
    TwoUsed T markLeft markRight i j r s :=
  ⟨h.left.child hT,h.right.child hT,h.diff⟩

theorem BothInside.compatible (h : BothInside T i j r s) (hT : (forestLabels (indexedForest T)).Nodup) :
    Compatible T {i,j} markLeft markRight := by
  intro m hm t ht
  obtain ⟨u,hu⟩ := h.mark_mem hm
  obtain rfl := Option.some.inj (ht.symm.trans (hu.child hT))
  exact ⟨Or.inr ((activeChild_some T hT _ _).mpr hu.first),
    Or.inr ((activeChild_some T hT _ _).mpr hu.second)⟩

theorem BothInside.members (h : BothInside T i j r s) (m : ℕ) (hm : m∈({i,j}:Labels)) :
    markLeft m∈(physicalFork S p T).labels ∧ markRight m∈(physicalFork S p T).labels := by
  obtain ⟨u,hu⟩ := h.mark_mem hm
  exact ⟨S.mem_plug _ ((mem_indexedForest_labels T _).mpr ⟨u,hu.first⟩),
    S.mem_plug _ ((mem_indexedForest_labels T _).mpr ⟨u,hu.second⟩)⟩

theorem inside_test (hn : (physicalFork S p T).labels.Nodup) (h : Inside T i r) :
    sitePairPayoff D (physicalFork S p T) i = laterTest D (internalTime (T r) i) := by
  obtain ⟨he,hs⟩ := h.level hn
  funext σ τ
  unfold sitePairPayoff
  rw [ite_eq_right hs,he]
  rfl

theorem BothInside.retime (h : BothInside T i j r s) (σ : Times) :
    BothInside (fun m => (T m).retimeClocks σ) i j r s := by
  have hh {m : ℕ} {l : Fin k} (h : Inside T m l) : Inside (fun n => (T n).retimeClocks σ) m l :=
    ⟨by rw [retime_labels]; exact h.first, by rw [retime_labels]; exact h.second,
      h.distinct,fun h' => h.split ((retime_shareLeaf σ _ _ _).mp h')⟩
  exact ⟨hh h.left,hh h.right,h.diff⟩

theorem BothInside.swap (h : BothInside T i j r s) : BothInside T j i s r :=
  ⟨h.right,h.left,h.diff.symm⟩

end
end SKSharp.Heat.Sites
