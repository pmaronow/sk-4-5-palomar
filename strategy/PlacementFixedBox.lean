module
public import PlacementExactWindow

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

open SKSharp.Scalar Deletion

variable {σ : Times} {S : Spine X} {L M R : CompactForest X} {U : CompactTree X}

variable {a₀ b₀ : X} {A : CompactTree X} {k : ℕ} {B : Fin k → CompactTree X}

theorem Frame.child_exact (hf : Frame T p A a₀ b₀ S B) (hp : p∈A.forkNodes)
    {τ : Times} (ht : ∀ q, q∉A.forkNodes → σ q=τ q)
    (j : Fin k) (hu : (B j).windowForks {u}=u::ₘ0)
    (he : (domain q (B j) (Function.update σ p q) u).Nonempty) :
    Window (domain q (B j) (Function.update σ p q) u) (slotLower (B j) τ u q)
      (slotUpper (B j) τ u) := by
  apply slot_exact_fixed hu he
  intro t hm
  have h : t∉A.forkNodes := fun hh => hf.late _ hh (indexed_node B j hm)
  rw [Function.update_of_ne (show t≠p from fun e => h (e ▸ hp)),ht t h]

theorem Frame.fixed_box (hf : Frame T p A a₀ b₀ S B) (hp : p∈A.forkNodes)
    {τ : Times} (ht : ∀ q, q∉A.forkNodes → σ q=τ q) {i j : Fin k} {e f : ClockLevel}
    (he : T=scalarTwoArms S p L M R (B i) (B j)) (hs : SplitSlots u v p S L M R (B i) (B j))
    (ho : StrictAt 0 (T.retimeClocks (pairTimes (Function.update σ p q) u v e f))) :
    let l := slotLower (B i) τ u q
    let r := slotUpper (B i) τ u
    let c := slotLower (B j) τ v q
    let d := slotUpper (B j) τ v
    let π := Function.update σ p q
    Window (domain q (B i) π u) l r ∧ Window (domain q (B j) π v) c d ∧
    ∀ x∈Icc l r, ∀ y∈Icc c d, Ordered 0 (T.retimeClocks (pairTimes π u v x y)) := by
  rw [he] at ho
  obtain ⟨h₁,h₂⟩ := (hs.factor ho e f).mp ho
  rw [Function.update_self] at h₁ h₂
  have hl := hf.child_exact hp ht i hs.ut (q:=q) ⟨e,h₁⟩
  have hc := hf.child_exact hp ht j hs.vu (q:=q) ⟨f,h₂⟩
  rw [he]
  refine ⟨hl,hc,fun x hx y hy => ?_⟩
  exact closure_pair (Function.update σ p q) u v _ (a:=0)
    (fun z hz w hw => (hs.factor ho z w).mpr (by rw [Function.update_self]; exact ⟨hz,hw⟩))
    x (hl.close hx) y (hc.close hy)

end
end SKSharp.Heat.Placement
