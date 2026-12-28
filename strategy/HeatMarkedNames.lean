module
public import HeatJointMarginal
public import RowLaw

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open Signed

theorem supported_and {T : Type} {K : SumFn T} {p q : T → Prop}
    (hp : Supported K p) (hq : Supported K q) : Supported K (fun t => p t ∧ q t) := by
  intro f g h
  let u (t : T) := if p t then f t else g t
  refine (hp f u (fun t ht => (ite_eq_left ht).symm)).trans (hq u g fun t ht => ?_)
  by_cases hpt : p t
  · exact (ite_eq_left hpt).trans (h t ⟨hpt,ht⟩)
  · exact ite_eq_right hpt

namespace MarkedNames

abbrev Name (O : Type) := O ⊕ (ℕ × Bool)

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

def mark {O : Type} (i : ℕ) (b : Bool) : Name O := .inr (i,b)

theorem mark_injective {O : Type} (b : Bool) : Function.Injective (mark (O := O) · b) := by
  intro i j h
  exact congrArg Prod.fst (Sum.inr.inj h)

def marks {O : Type} (i : ℕ) : List (Name O) := [mark i false,mark i true]

theorem mark_distinct {O : Type} (i : ℕ) : (mark (O := O) i false) ≠ mark i true := fun h =>
  Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj h))

variable {O : Type} [Fintype O]

def active (A : Cavity.Labels) : Finset (Name O) :=
  (Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩) ∪
  A.map ⟨(mark · false),mark_injective false⟩ ∪ A.map ⟨(mark · true),mark_injective true⟩

@[simp] theorem active_original (A : Cavity.Labels) (x : O) : Sum.inl x ∈ active A := by
  simp [active]

@[simp] theorem active_mark (A : Cavity.Labels) (i : ℕ) (b : Bool) : mark (O := O) i b ∈ active A ↔ i ∈ A := by
  cases b <;> simp [active,mark]

theorem active_insert (A : Cavity.Labels) (i : ℕ) :
    active (O := O) (insert i A) = insert (mark i false) (insert (mark i true) (active A)) := by
  ext x
  rcases x with x|⟨j,b⟩
  · simp [mark]
  · change mark j b ∈ _ ↔ mark j b ∈ _
    simp only [active_mark,Finset.mem_insert]
    cases b <;> simp [mark]

theorem active_mono {A B : Cavity.Labels} (h : A ⊆ B) : active (O := O) A ⊆ active B := by
  intro x hx
  rcases x with x|⟨i,b⟩
  · exact active_original _ _
  · change mark i b ∈ active A at hx
    exact (active_mark B i b).mpr (h ((active_mark A i b).mp hx))

def valid (n : ℕ) (A : Cavity.Labels) (t : Tree (Name O) n) : Prop := labels n t = (active A).val

theorem count_valid {n : ℕ} {A : Cavity.Labels} {t : Tree (Name O) n} (ht : valid n A t)
    {x : Name O} (hx : x ∈ active A) : (labels n t).count x = 1 := by
  rw [ht]
  exact count_eq_one_of_mem (active A).nodup hx

theorem label_not_mem_of_valid {n : ℕ} {A : Cavity.Labels} {t : Tree (Name O) n} (ht : valid n A t)
    {x : Name O} (hx : x ∉ active A) : x ∉ labels n t := ht.symm ▸ hx

theorem present_eq {n : ℕ} {A : Cavity.Labels} {t : Tree (Name O) n} (ht : valid n A t) :
    (labels n t).toFinset = active A := by
  rw [ht]
  exact Finset.val_toFinset _

theorem choices_valid {n : ℕ} {A : Cavity.Labels} {t : Tree (Name O) n} (ht : valid n A t)
    {i : ℕ} (hi : i ∉ A) (mass : ℕ → ℝ) (u : ℝ) :
    Supported (many mass n u (marks i) t) (fun B => valid n (insert i A) B ∧
      prune (fun x => x ∈ active A) n B = prune (fun x => x ∈ active A) n t) := by
  refine supported_and ?_ (many_forget mass n u (marks i) t (fun x => x ∈ active A) ?_)
  · apply (many_labels mass n u (marks i) t).mono
    intro B hB
    unfold valid
    rw [hB,ht,active_insert]
    have hl : mark (O := O) i false ∉ active A := fun hm => hi ((active_mark A i false).mp hm)
    have hr : mark (O := O) i true ∉ active A := fun hm => hi ((active_mark A i true).mp hm)
    have hlr : mark (O := O) i false ∉ insert (mark (O := O) i true) (active A) := by
      simp [mark_distinct,hl]
    rw [Finset.insert_val_of_notMem hlr,Finset.insert_val_of_notMem hr]
    change (mark (O := O) i false ::ₘ mark i true ::ₘ 0) + _ = _
    rw [cons_add,cons_add,zero_add]
  · intro x hx
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simpa only [active_mark] using hi

theorem pairHeight_preserved {n : ℕ} {A : Cavity.Labels} {t B : Tree (Name O) n}
    (ht : valid n A t) {i : ℕ} (hB : valid n (insert i A) B)
    (hp : prune (fun x => x ∈ active A) n B = prune (fun x => x ∈ active A) n t)
    {j : ℕ} (hj : j ∈ A) :
    pairHeight (mark j false) (mark j true) n B = pairHeight (mark j false) (mark j true) n t := by
  have hl : mark (O := O) j false ∈ active A := (active_mark A j false).mpr hj
  have hr : mark (O := O) j true ∈ active A := (active_mark A j true).mpr hj
  have hinc : active (O := O) A ⊆ active (insert i A) := active_mono (Finset.subset_insert i A)
  exact pairHeight_invariant_prune (fun x => x ∈ active A) hl hr hp
    (count_valid hB (hinc hl)) (count_valid hB (hinc hr)) (count_valid ht hl) (count_valid ht hr)

end MarkedNames
end
end SKSharp.Heat
