module
public import HeatJointPower

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat.SKRow.Schedule
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames Signed Cavity

variable {n k : ℕ} (P : Schedule n k) {O : Type} [Fintype O]

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

theorem tags_not_original (A : Labels) {x : Name O} (hx : x∈tags marks A) :
    x ∉ active (O := O) ∅ := by
  simp only [tags,List.mem_flatMap,marks,List.mem_cons,List.not_mem_nil,or_false] at hx
  obtain ⟨i,_,rfl|rfl⟩ := hx
    <;> simp

set_option backward.isDefEq.respectTransparency false in
theorem jointValue_original {A : Labels} {base B : P.MarkTree O}
    (hvalid : valid P.rootIndex ∅ base) (hReach : Reach P.rootIndex (tags marks A) base B)
    (F : (O → Configuration n) → ℝ) (ζ : ℝ) :
    P.jointValue (fun _ _ => 1) (active A) (fun a => F (oldReadOn _ a)) ζ B 0 =
      P.W F (fun _ => 1) false ∅ ∅ base ζ := by
  let M : Finset (Name O) := active ∅
  let MM : Finset (Name O) := active A
  let f : Assignment (Configuration (n+1)) M → ℝ := fun a => F (oldReadOn _ a)
  have hA : M ⊆ MM := active_mono (Finset.empty_subset _)
  have he : (fun a : Assignment (Configuration (n+1)) MM => f (restrictAssignment hA a)) =
      (fun a => F (oldReadOn _ a)) := by
    funext a
    unfold f
    congr 1
    funext x
    unfold oldReadOn
    rw [read_restrict hA a (active_original ∅ x)]
  rw [← he,P.jointValue_restrict hA f B (fun x hx => count_valid (reach_valid hvalid hReach) hx)]
  have hpr : prune (fun x => x∈M) P.rootIndex B = prune (fun x => x∈M) P.rootIndex base :=
    hReach.forget _ (fun _ hx => tags_not_original A hx)
  rw [P.jointValue_one_prune f ζ hpr]
  unfold f W markedJointTest markedJointTestOn restPart lastPart oldReadOn
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in

theorem jointValue_transfer_valid (hn : 0<n) (hα : P.alpha≠0)
    {A : Labels} {B : P.MarkTree O} (hv : valid P.rootIndex A B) (hLive : Live P.rootIndex B)
    (F : Assignment (Configuration (n+1)) (active (O := O) A) → ℝ) (hF : ∀ a, 0≤F a)
    {ζ : ℝ} (hζ : ζ∈I) :
    P.jointValue (fun _ _ => 1) (active A) F ζ B 0 ≤
      partitionLoss P.scalarRate (leaves P.rootIndex B) * P.jointValue (fun _ _ => 1) (active A) F 1 B 0 := by
  let i := A.sup id+1
  have hi : i ∉ A := fun h => by
    have h' := Finset.le_sup (f := id) h
    dsimp [i] at h'
    omega
  have hfresh (b : Bool) : mark (O := O) i b ∉ labels P.rootIndex B := by
    rw [show labels P.rootIndex B = (active (O := O) A).val from hv]
    simpa using hi
  have hmem (x : Name O) (hx : x∈active A) : x∈labels P.rootIndex B := by
    rw [show labels P.rootIndex B = (active (O := O) A).val from hv]
    exact Finset.mem_val.mpr hx
  exact P.jointValue_transfer hn hα F hF (mark_distinct i) B hLive (hfresh false) (hfresh true) hmem hζ

theorem jointValue_add {X : Type} (M : Finset X) (F G : Assignment (Configuration (n+1)) M → ℝ)
    (ζ : ℝ) (B : Tree X P.rootIndex) :
    P.jointValue (fun _ _ => 1) M (fun a => F a+G a) ζ B 0 =
      P.jointValue (fun _ _ => 1) M F ζ B 0 + P.jointValue (fun _ _ => 1) M G ζ B 0 := by
  unfold jointValue
  simp only [add_mul,Finset.sum_add_distrib]

end
end SKSharp.Heat.SKRow.Schedule
