module
public import SitesScalarMap
public import SpineSideTrim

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

lemma scalar_drop (hT : T.forward p)
    (hn : ((side (.inl x) (.inl y) p q).plug T).labels.Nodup)
    (ha : Sum.inl (b 0) ∈ T.labels) (hd : Sum.inl (b 1) ∈ T.labels)
    (hm : ∀ j, mark i j ∈ T.labels) :
    scalarFactor Q μ (pair (b 0) (b 1)) {i} ((side (.inl x) (.inl y) p q).plug T) =
      scalarFactor Q μ (pair (b 0) (b 1)) {i} T := by
  let M := T.labels.toFinset
  have h (x : Name O) : x ∈ M ↔ x ∈ T.labels := Multiset.mem_toFinset
  obtain ⟨U,hu⟩ := trim_some_of_mem T (fun x => x ∈ M) ha ((h _).mpr ha)
  have hmem (v : Name O) (hv : v ∈ M) :
      v ∈ ((side (.inl x) (.inl y) p q).plug T).labels := by
    rw [plug_labels]; exact Multiset.mem_add.mpr (.inr ((h v).mp hv))
  have hnd := hn
  rw [plug_labels,side_labels,Multiset.nodup_add] at hnd
  have hx : Sum.inl x ∉ M := fun hx =>
    Multiset.disjoint_left.mp hnd.2.2 (by simp) ((h _).mp hx)
  have hy : Sum.inl y ∉ M := fun hy =>
    Multiset.disjoint_left.mp hnd.2.2 (by simp) ((h _).mp hy)
  have he := (trim_side (.inl x) (.inl y) p q T _ hx hy).trans hu
  exact (scalar_trim Q μ i _ U (b 0) (b 1) (side_forward _ _ p q T hT) hn hmem he
    ((h _).mpr ha) ((h _).mpr hd) (fun j => (h _).mpr (hm j))).trans
    (scalar_trim Q μ i T U (b 0) (b 1) (CompactTree.forward_mono bot_le hT) hnd.2.1
      (fun v => (h v).mp) hu ((h _).mpr ha) ((h _).mpr hd) (fun j => (h _).mpr (hm j))).symm

end
end SKSharp.Heat.Sites
