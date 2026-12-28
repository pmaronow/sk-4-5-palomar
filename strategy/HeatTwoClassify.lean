module
public import UQMixedSites
public import HeatCombPrefix
public import HeatTwoInactive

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
variable {R : Route (Name O)} {I : Labels}

def OffPair (V : CompactTree (Name O)) (p : Level) (I : Labels) :=
  ∀ m∈I, ¬V.shareLeaf (markLeft m) (markRight m) ∧ V.sharedLevel (markLeft m) (markRight m)≠p

theorem OffPair.compatible (h : OffPair R.tree p I)
    (hf : Frame R.tree p A a b S T) : Compatible T I markLeft markRight := by
  have hn := hf.names
  rw [hf.plug] at hn
  exact compatible_of_away hn (fun m hm => by rw [← hf.plug]; exact (h m hm).2)

theorem active_exterior {x : Name O} (hx : x∈(physicalFork S p T).labels) (h : activeChild T x=none) :
    x∈S.labels := by
  rw [Spine.plug_labels] at hx
  exact (Multiset.mem_add.mp hx).resolve_right ((activeChild_none T _).mp h)

theorem classify_mark (hn : (physicalFork S p T).labels.Nodup)
    (h₁ : markLeft i∈(physicalFork S p T).labels) (h₂ : markRight i∈(physicalFork S p T).labels)
    (hs : ¬(physicalFork S p T).shareLeaf (markLeft i) (markRight i))
    (he : (physicalFork S p T).sharedLevel (markLeft i) (markRight i)≠p)
    (h : pairChild T (markLeft i) (markRight i)=some r) :
    Inside T i r ∨ ∃ x, OutsideOne S T i r x := by
  obtain ⟨hl,hr⟩ := pairChild_split_away S p T hn (markLeft i) (markRight i) he r h
  have hF := Cubic.forest_nodup hn
  rcases hl with hl|hl
  · have hy : activeChild T (markRight i)=some r := by simpa only [pairChild,hl] using h
    exact Or.inr ⟨_,active_exterior h₁ hl,Or.inl ⟨rfl,(activeChild_some T hF _ _).mp hy⟩⟩
  have hx := (activeChild_some T hF _ _).mp hl
  rcases hr with hr|hr
  · exact Or.inr ⟨_,active_exterior h₂ hr,Or.inr ⟨rfl,hx⟩⟩
  have hy := (activeChild_some T hF _ _).mp hr
  refine Or.inl ⟨hx,hy,mark_distinct i,fun hxy => hs ?_⟩
  have hmem : markRight i∈(CompactTree.fork p (indexedForest T)).labels :=
    (mem_indexedForest_labels T _).mpr ⟨_,hy⟩
  rw [S.shareLeaf_plug _ _ _ (S.omitsOutside_of_plug_nodup _ hn hmem)]
  exact (indexed_share T _ _).mpr ⟨_,hxy⟩

theorem pair_slots_classify [Fintype O] (hN : R.tree.labels = (active {i,j}).val)
    (h : OffPair R.tree p {i,j}) (hf : Frame R.tree p A a b S T)
    (hu : TwoUsed T markLeft markRight i j r s) :
    BothInside T i j r s ∨
    (∃ x, OutsideOne S T i r x ∧ Inside T j s) ∨
    (∃ y, Inside T i r ∧ OutsideOne S T j s y) ∨
    (∃ x y, OutsideOne S T i r x ∧ OutsideOne S T j s y) := by
  have mark {m : ℕ} {u : Fin k} (hm : m∈({i,j}:Labels))
      (hz : pairChild T (markLeft m) (markRight m)=some u) :
      Inside T m u ∨ ∃ x, OutsideOne S T m u x := by
    have hn := hf.names
    obtain ⟨h₁,h₂⟩ := h m hm
    have hx : markLeft m∈R.tree.labels := hN.symm ▸ ((active_mark _ _ false).mpr hm)
    have hy : markRight m∈R.tree.labels := hN.symm ▸ ((active_mark _ _ true).mpr hm)
    rw [hf.plug] at hx hy hn h₁ h₂
    exact classify_mark hn hx hy h₁ h₂ hz
  rcases mark (Finset.mem_insert_self ..) hu.left with hl|⟨x,hl⟩ <;>
    rcases mark (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hu.right with hr|⟨y,hr⟩
  · exact .inl ⟨hl,hr,hu.diff⟩
  · exact .inr (.inr (.inl ⟨_,hl,hr⟩))
  · exact .inr (.inl ⟨_,hl,hr⟩)
  exact .inr (.inr (.inr ⟨_,_,hl,hr⟩))

end
end SKSharp.Heat.Sites
