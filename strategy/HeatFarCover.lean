module
public import HeatFarSlotMeas
public import PlacementMultiplicity

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

variable {a c x y : X} {T : CompactTree X} {n : ℕ} {q : Level}

open Placement
variable {L : List Level} {γ : Z × Times → Times} {lo hi : Z → Level} {m j : ℕ} {w : ℝ}

variable {U V e : ℝ} {o : Option Level} {σ : Times}

mutual
  theorem fork_image (T : CompactTree X) (σ : Times) :
      (T.retimeClocks σ).forkNodes = T.forkNodes.image σ := by
    cases T with
    | leaf => simp [CompactTree.retimeClocks,forkNodes]
    | fork q cs => simp [CompactTree.retimeClocks,forkNodes,forest_image cs σ]
  termination_by structural T

  theorem forest_image (cs : CompactForest X) (σ : Times) :
      forestForkNodes (cs.retimeClocks σ) = (forestForkNodes cs).image σ := by
    cases cs with
    | nil => simp [CompactForest.retimeClocks,forestForkNodes]
    | cons T ts => simp [CompactForest.retimeClocks,forestForkNodes,fork_image T σ,forest_image ts σ,Finset.image_union]
  termination_by structural cs
end

structure SlotWindow (T : CompactTree X) (L : List Level) (a c : X) (t l r : Level)
    (γ : Times → Times) : Prop where
  fresh : ∀ σ k, k∈L → γ σ k=σ k
  fixed : ∀ σ k, k∈T.forkNodes → k∉L → γ σ k∈Icc l r
  anchor : ∀ σ, γ σ (T.sharedLevel a c)=t
  top : ∀ σ, γ σ 1=1
  inside : t∈Icc l r

def maskTimes (o : Option Level) (σ : Times) (q : Level) : Times :=
  o.elim σ (fun v => Function.update σ v q)

def maskHit (o : Option Level) (l r : Level) (σ : Times) := ∀ v∈o, σ v∈Icc l r

def maskCost (o : Option Level) (e : ℝ) := o.elim 1 (fun _ => e)

theorem maskCost_nonneg (o : Option Level) (he : 0≤e) : 0 ≤ maskCost o e := by
  cases o <;> simp [maskCost,he]

theorem maskTimes_fixed {p : Level} (hp : p∉o) (σ : Times) (q : Level) :
    maskTimes o σ q p=σ p := by
  cases o with
  | none => rfl
  | some v => exact Function.update_of_ne (show p≠v from fun h => hp (h ▸ Option.mem_some_self _)) q σ

theorem SlotWindow.cover {t l r : Level} {φ : Times → Times}
    (h : SlotWindow T L a c t l r φ) (q : Level) (hh : maskHit o l r (maskTimes o σ q)) :
    ∀ s∈(T.retimeClocks (φ (maskTimes o σ q))).forkNodes,
      s∈L.toFinset.image σ ∨ s∈Icc l r := by
  intro s hs
  rw [fork_image] at hs
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  by_cases hL : k∈L
  · rw [h.fresh _ _ hL]
    by_cases he : k∈o
    · exact .inr (hh k he)
    exact .inl (Finset.mem_image.mpr ⟨k,List.mem_toFinset.mpr hL,(maskTimes_fixed he σ q).symm⟩)
  exact .inr (h.fixed _ k hk hL)

end
end SKSharp.Heat.Spine
