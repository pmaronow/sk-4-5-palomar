module

public import SKUpper.Assemblies.VI.ReservedMoveChartsV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SKUpper

theorem reservedAddressShapeV4_injective {v : ℕ} :
    Function.Injective (@reservedAddressShapeV4 v) := by
  rintro (i | i) (j | j) h <;> simp [reservedAddressShapeV4, Fin.val_inj] at h ⊢ <;> exact h

theorem reservedMoveShapeV4_injective {v k : ℕ} :
    Function.Injective (@reservedMoveShapeV4 v k) := by
  rintro (⟨i,j⟩ | (⟨i,a⟩ | (⟨a,b⟩ | (a | a))))
    (⟨i',j'⟩ | (⟨i',a'⟩ | (⟨a',b'⟩ | (a' | a')))) h <;>
    simp [reservedMoveShapeV4, reservedAddressShapeV4_injective.eq_iff, Fin.val_inj] at h ⊢ <;> exact h

def reservedAddressIndexOfNativeV4 {v : ℕ} : AddressChoice v → ReservedAddressIndexV4 v
  | .inl i => .inl i
  | .inr (i,_) => .inr i

theorem reservedAddressShapeV4_ofNative {v : ℕ} (b : AddressChoice v) :
    reservedAddressShapeV4 (reservedAddressIndexOfNativeV4 b) = ReservedAddressShape.ofNative b := by
  rcases b with i | ⟨i,w⟩ <;> rfl

def reservedMoveIndexOfNativeV4 {v k : ℕ} : WithinMove v k → ReservedMoveIndexV4 v k
  | .oldPair i j _ => .inl (i,j)
  | .oldFresh i a => .inr (.inl (i,reservedAddressIndexOfNativeV4 a))
  | .separate a b => .inr (.inr (.inl (reservedAddressIndexOfNativeV4 a, reservedAddressIndexOfNativeV4 b)))
  | .same a => .inr (.inr (.inr (.inl (reservedAddressIndexOfNativeV4 a))))
  | .branch a _ => .inr (.inr (.inr (.inr (reservedAddressIndexOfNativeV4 a))))

theorem reservedMoveShapeV4_ofNative {v k : ℕ} (u : WithinMove v k) :
    reservedMoveShapeV4 (reservedMoveIndexOfNativeV4 u) = ReservedMoveShape.ofNative u := by
  cases u <;> simp [reservedMoveIndexOfNativeV4, reservedMoveShapeV4, ReservedMoveShape.ofNative,
    reservedAddressShapeV4_ofNative]

theorem reservedMoveShapeV4_mem_range_of_read {v k : ℕ} {shape : ReservedMoveShape}
    {ranks : List ℝ} {u : WithinMove v k} (h : shape.read ranks = some u) :
    shape ∈ Set.range (@reservedMoveShapeV4 v k) :=
  ⟨reservedMoveIndexOfNativeV4 u, (reservedMoveShapeV4_ofNative u).trans (ReservedMoveShape.ofNative_of_read h)⟩

theorem reservedMoveChartV4_eq_zero_of_not_in_range (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (shape : ReservedMoveShape) (h : shape ∉ Set.range (@reservedMoveShapeV4 v k)) :
    reservedMoveChartV4 D T F shape = 0 := by
  funext w
  unfold reservedMoveChartV4
  cases hr : shape.read (v := v) (k := k) (List.ofFn w) with
  | none => rfl
  | some u => exact (h (reservedMoveShapeV4_mem_range_of_read hr)).elim

theorem sum_reservedMoveShapeV4_eq_finiteSupported {v k : ℕ} (S : Finset ReservedMoveShape)
    (f : ReservedMoveShape → ℝ) (hS : ∀ s ∉ S, f s = 0)
    (hRange : ∀ s ∉ Set.range (@reservedMoveShapeV4 v k), f s = 0) :
    (∑ i : ReservedMoveIndexV4 v k, f (reservedMoveShapeV4 i)) = ∑ s ∈ S, f s := by
  classical
  let T := (Finset.univ : Finset (ReservedMoveIndexV4 v k)).image reservedMoveShapeV4
  have memT (s : ReservedMoveShape) : s ∈ T ↔ s ∈ Set.range (@reservedMoveShapeV4 v k) := by
    simp [T, Set.mem_range]
  calc
    _ = ∑ s ∈ T, f s := (Finset.sum_image (fun _ _ _ _ eq => reservedMoveShapeV4_injective eq)).symm
    _ = ∑ s ∈ T ∪ S, f s := Finset.sum_subset Finset.subset_union_left (fun s _ hs => hRange s ((memT s).not.mp hs))
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun s _ hs => hS s hs)).symm

end SKUpper
