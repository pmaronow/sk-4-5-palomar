module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper.Marked

def internalChildren {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) : ℕ :=
  ([FieldStep.advance,.left,.right].filter (fun s =>
    (fieldNodeDepth G.tree (p ++ [s])).isSome && decide (C.point (p ++ [s]) = C.point p))).length

def clusterPaths {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i : Fin (v+1)) (paths : List (List FieldStep)) :=
  paths.filter (fun p => decide (C.point p = (i,T.level i)))

def ValidEnumeration {k : ℕ} (G : OriginalTree k) (paths : List (List FieldStep)) : Prop :=
  paths.Nodup ∧ ∀ p, p ∈ paths ↔ (fieldNodeDepth G.tree p).isSome = true

def ClusterInternalCountStatement : Prop :=
  ∀ (k v : ℕ) (G : OriginalTree k) (T : MarkedSkeleton v k) (C : FieldContraction T G)
    (paths : List (List FieldStep)), ValidEnumeration G paths → ∀ i,
    let ps := clusterPaths C i paths
    (ps.map (internalChildren C)).sum + 1 = ps.length

def ClusterExitCountStatement : Prop :=
  ∀ (k v : ℕ) (G : OriginalTree k) (T : MarkedSkeleton v k) (C : FieldContraction T G)
    (paths : List (List FieldStep)), ValidEnumeration G paths → ∀ i,
    let ps := clusterPaths C i paths
    (outgoingCount T i : ℤ) =
      (ps.map (fun p => (nativeChildren G p : ℤ) - (internalChildren C p : ℤ))).sum

theorem fieldClusterDegree (inside : ClusterInternalCountStatement) (outside : ClusterExitCountStatement) :
    FieldClusterDegreeStatement := by
  intro k v G T C paths hn he i
  let ps := clusterPaths C i paths
  have hlen : (ps.map (internalChildren C)).sum + 1 = ps.length :=
    inside k v G T C paths ⟨hn,he⟩ i
  have hf := outside k v G T C paths ⟨hn,he⟩ i
  change (outgoingCount T i : ℤ) = 1 + (ps.map (fun p => (nativeChildren G p : ℤ) - 1)).sum
  change (outgoingCount T i : ℤ) = (ps.map (fun p => (nativeChildren G p : ℤ) - (internalChildren C p : ℤ))).sum at hf
  have add (xs : List (List FieldStep)) :
      (xs.map (fun p => (nativeChildren G p : ℤ) - (internalChildren C p : ℤ))).sum +
      ((xs.map (internalChildren C)).sum : ℤ) =
      (xs.map (fun p => (nativeChildren G p : ℤ) - 1)).sum + xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
  rw [hf]
  have e := add ps
  omega

end SKUpper.Marked
