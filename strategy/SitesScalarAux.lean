module
public import SitesDetached
public import SpineAuxCases

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (P : CompactForest FourNames) (H : PairSpin D → ℝ)

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]
  {Ω : Type} [MeasurableSpace Ω] {Γ : Type} [MeasurableSpace Γ] [Fintype Γ] [MeasurableSingletonClass Γ]
  (U₀ : Option Level) (t : Level)
open scoped InnerProductSpace ProbabilityTheory

open CompactTree
variable {k m l r d c v : Name O} {R : CompactForest (Name O)}

theorem scalar_aux (a b : O) (ho : orderedForest t R)
    (hl : forestLabels R = k ::ₘ l ::ₘ v ::ₘ 0)
    (hT : T.forward t) (hn : ((sideFrame t R).plug T).labels.Nodup)
    (ha : Sum.inl a ∈ T.labels) (hb : Sum.inl b ∈ T.labels)
    (hm : ∀ j, mark i j = k ∨ mark i j ∈ T.labels) :
    scalarFactor Q μ (pair a b) {i} ((sideFrame t R).plug T) =
      scalarFactor Q μ (pair a b) {i} ((sideFrame t (.cons (twig k) .nil)).plug T) := by
  let M := insert k T.labels.toFinset
  have hmem (z : Name O) : z ∈ M ↔ z = k ∨ z ∈ T.labels := by simp [M]
  have hk : k ∈ M := Finset.mem_insert_self ..
  have hnd := hn
  rw [frame_labels,hl,Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,zero_add] at hnd
  simp only [Multiset.nodup_cons,Multiset.mem_cons,not_or] at hnd
  have hx : l ∉ M := fun he => ((hmem _).mp he).elim (Ne.symm hnd.1.1) hnd.2.1.2
  have hy : v ∉ M := fun he => ((hmem _).mp he).elim (Ne.symm hnd.1.2.1) hnd.2.2.1
  let Y := (sideFrame t (.cons (twig k) .nil)).plug T
  have hY : Y.labels = k ::ₘ T.labels := by
    unfold Y
    simp only [frame_labels,forestLabels,twig,CompactTree.labels,add_zero,Multiset.cons_add,zero_add]
  have hYd : Y.labels.Nodup := by
    rw [hY,Multiset.nodup_cons]; exact ⟨hnd.1.2.2,hnd.2.2.2⟩
  have hM (z) (hz : z ∈ M) : z ∈ Y.labels := by rw [hY,Multiset.mem_cons]; exact (hmem z).mp hz
  have hM' (z) (hz : z ∈ M) : z ∈ ((sideFrame t R).plug T).labels := by
    rw [frame_labels,hl,Multiset.mem_add]
    rcases (hmem z).mp hz with rfl|he
    · exact .inl (by simp)
    · exact .inr he
  obtain ⟨V,hv⟩ := trim_some_of_mem Y (fun x => x ∈ M) (hM _ hk) hk
  have hu := (trim_sideFrame R ho hl _ hk hx hy T).trans hv
  have h₁ := (hmem _).mpr (.inr ha)
  have h₂ := (hmem _).mpr (.inr hb)
  have h₃ (j) := (hmem _).mpr (hm j)
  have hy' : Y.forward 0 := frame_order (t := t) (.cons (twig k) .nil) ⟨by simp [twig],trivial,trivial⟩ T hT
  exact (scalar_trim Q μ i _ _ a b (frame_order R ho T hT) hn hM' hu h₁ h₂ h₃).trans
    (scalar_trim Q μ i Y _ a b hy' hYd hM hv h₁ h₂ h₃).symm

end
end SKSharp.Heat.Sites
