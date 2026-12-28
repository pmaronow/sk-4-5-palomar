module
public import SKUpper.Marked.SubdivisionMeets

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper.Subdivision

def dropPointV13 {v : ℕ} (i : Fin (v+1)) (b : TreeAddress (v+1)) : TreeAddress v :=
  (i.predAbove b.1,b.2)

theorem dropPoint_pointV13 {v : ℕ} (i : Fin (v+1)) (q : Level) (a : TreeAddress v) :
    dropPointV13 i (point i q a) = a := by
  rcases a with ⟨j,r⟩
  by_cases h : j = i ∧ r ≤ q
  · have eq := h.1
    subst j
    exact Prod.ext (by
      change i.predAbove (if i = i ∧ r ≤ q then pivot i else keep i i) = i
      rw [ite_eq_left ⟨rfl,h.2⟩, Fin.predAbove_castSucc_of_le i i le_rfl]) rfl
  · exact Prod.ext (by
      change i.predAbove (if j = i ∧ r ≤ q then pivot i else keep i j) = j
      rw [ite_eq_right h,Fin.predAbove_succAbove]) rfl

theorem dropPoint_legalV13 {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i) {b : TreeAddress (v+1)}
    (hb : legalAddress (skeleton T i q lo hi) b) :
    legalAddress T (dropPointV13 i b) ∧ point i q (dropPointV13 i b) = b := by
  rcases b with ⟨j,r⟩
  by_cases hj : j = pivot i
  · subst j
    have hr : r = q ∨ T.level (T.parent i) < r ∧ r < q := by
      simpa only [legalAddress,skeleton,level_pivot,parent_pivot,level_keep,Set.mem_Ioo] using hb
    have bound : T.level (T.parent i) < r ∧ r ≤ q := hr.elim
      (fun h => ⟨h ▸ lo,h.le⟩) (fun h => ⟨h.1,h.2.le⟩)
    have e : dropPointV13 i (pivot i,r) = (i,r) := Prod.ext
      (Fin.predAbove_castSucc_of_le i i le_rfl) rfl
    rw [e]
    exact ⟨Or.inr ⟨bound.1,bound.2.trans_lt hi⟩,
      Prod.ext (ite_eq_left ⟨rfl,bound.2⟩) rfl⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
  have e : dropPointV13 i (keep i j,r) = (j,r) := Prod.ext
    (Fin.predAbove_succAbove i j) rfl
  rw [e]
  by_cases h : j = i
  · subst j
    have hr : r = T.level i ∨ q < r ∧ r < T.level i := by
      simpa only [legalAddress,skeleton,level_keep,parent_keep,ite_true,level_pivot,Set.mem_Ioo] using hb
    have hq := hr.elim (fun e => e ▸ hi) And.left
    exact ⟨hr.imp_right (fun h => ⟨lo.trans h.1,h.2⟩),
      Prod.ext (ite_eq_right (fun h => hq.not_ge h.2)) rfl⟩
  · have hr : legalAddress T (j,r) := by
      simpa only [legalAddress,skeleton,level_keep,parent_keep,ite_eq_right h] using hb
    exact ⟨hr,Prod.ext (ite_eq_right (fun a => h a.1)) rfl⟩

theorem dropPoint_meetV13 {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i) {b c : TreeAddress (v+1)}
    (hb : legalAddress (skeleton T i q lo hi) b) (hc : legalAddress (skeleton T i q lo hi) c) :
    addressMeet T (dropPointV13 i b) (dropPointV13 i c) =
      addressMeet (skeleton T i q lo hi) b c := by
  calc
    _ = addressMeet (skeleton T i q lo hi) (point i q (dropPointV13 i b))
          (point i q (dropPointV13 i c)) := (point_meet T i q lo hi _ _).symm
    _ = _ := congrArg₂ _ (dropPoint_legalV13 T i q lo hi hb).2
      (dropPoint_legalV13 T i q lo hi hc).2

end SKUpper.Subdivision
