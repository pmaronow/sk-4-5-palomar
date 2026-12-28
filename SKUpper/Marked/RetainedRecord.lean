module
public import SKUpper.Marked.Mesh
public import SKUpper.Marked.GenealogyShared

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem finite_schedule {k : ℕ} (G : OriginalTree k) : (range G.level).Finite := by
  apply (Set.finite_range (fun i : Fin (G.depth+1) => G.level i.val)).subset
  rintro _ ⟨n,rfl⟩
  by_cases h : n ≤ G.depth
  · exact ⟨⟨n,by omega⟩, rfl⟩
  · refine ⟨⟨G.depth,by omega⟩, ?_⟩
    apply le_antisymm _ (G.schedule.1 (by omega))
    rw [G.schedule.2.2]
    exact (G.level n).2.1

def experimentMesh {k l : ℕ} (G : OriginalTree k) (mark : Fin l → Level) :
    RetainedMesh (range G.level ∪ range mark) :=
  upperMesh _ ((finite_schedule G).union (finite_range mark))

theorem retained_tree {k : ℕ} (G : OriginalTree k) {F : Set Level}
    (M : RetainedMesh F) (hs : range G.level ⊆ F) (n : ℕ) : M.tree G n = G := by
  have e : M.round n ∘ G.level = G.level := funext (fun d => M.retain n _ (hs ⟨d,rfl⟩))
  cases G
  simp_all [RetainedMesh.tree]

theorem retained_field {m d : ℕ} (R : CascadeRow m) {F : Set Level} (M : RetainedMesh F)
    (n : ℕ) (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (b : SpinAddress T)
    (x : Fin m → ℝ) (z : Records (VectorBrownianSample m) (Configuration m) T) (r : Level) :
    fieldAlong (M.row R n) q T b x z r = fieldAlong R q T b x z r := by
  induction T generalizing x with
  | leaf => rfl
  | fork S U ih jh =>
    cases b with
    | inl b => exact ih b x z.1
    | inr b => exact jh b x z.2
  | @advance d U ih =>
    simp only [fieldAlong]
    split_ifs
    · rfl
    · exact ih b (edgeField R (q (d+1)) x z.1 (q d)) z.2

theorem experiment_prefixes {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) (n : ℕ)
    (z : Records (VectorBrownianSample m) (Configuration m) G.tree) :
    let M := experimentMesh G mark
    M.tree G n = G ∧ ∀ h, fieldAlong (M.row R n) (M.round n ∘ G.level) G.tree
        (G.labels (path h)) 0 z (M.round n (mark h)) =
      fieldAlong R G.level G.tree (G.labels (path h)) 0 z (mark h) := by
  intro M
  have es (d) := M.retain n (G.level d) (Or.inl (mem_range_self d))
  refine ⟨retained_tree G M subset_union_left n, fun h => ?_⟩
  rw [show M.round n ∘ G.level = G.level from funext es, M.retain n _ (Or.inr (mem_range_self h))]
  exact retained_field _ _ _ _ _ _ _ _ _

end SKUpper.Marked
