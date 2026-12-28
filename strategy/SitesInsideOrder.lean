module
public import SitesScalarDrop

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

mutual
  lemma forward_rename {Y : Type} (e : X → Y) (P : CompactTree X) (p : Level)
      (h : P.forward p) : (P.rename e).forward p := by
    cases P with
    | leaf => trivial
    | fork q R => exact ⟨h.1,forwardForest_rename e R q h.2⟩
  lemma forwardForest_rename {Y : Type} (e : X → Y) (P : CompactForest X) (p : Level)
      (h : P.forward p) : (P.rename e).forward p := by
    cases P with
    | nil => trivial
    | cons R K => exact ⟨forward_rename e R p h.1,forwardForest_rename e K p h.2⟩
end

lemma clipped_forward (ho : T.forward 0) : clipped D ht G i T = response D ht G i T := by
  have h := Rearranged.restore_realize id 0 (shapeOf T).1 (shapeOf T).2
  rw [clip_eq _ _ _ ho,mapClocks_id,realize_shapeOf] at h
  rw [clipped_value,h,response]

lemma six_mem (P : CompactTree FourNames) (hp : P.labels = sixLabels)
    (hb : Function.Injective b) (j : FourNames) : sixIncl b i j ∈ (P.rename (sixIncl b i)).labels := by
  rw [CompactTree.rename_mem _ (sixIncl_injective i b hb),hp]
  fin_cases j <;> simp [sixLabels]

lemma six_disjoint (P : CompactTree FourNames) (hp : P.labels = sixLabels)
    (hx : ∀ k, x ≠ b k) : Sum.inl x ∉ (P.rename (sixIncl b i)).labels := by
  rw [CompactTree.rename_labels,hp]
  simp [sixLabels,sixIncl,oldIncl,thermalHeatName,mark,hx]

lemma six_side_nodup (P : CompactTree FourNames) (hp : P.labels = sixLabels)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k) :
    ((side (.inl x) (.inl y) p q).plug (P.rename (sixIncl b i))).labels.Nodup := by
  have hh : (P.rename (sixIncl b i)).labels.Nodup := by
    rw [CompactTree.rename_labels,hp]
    exact Multiset.Nodup.map (sixIncl_injective i b hb) sixLabels_nodup
  rw [plug_labels,side_labels,Multiset.cons_add,Multiset.cons_add,zero_add]
  exact Multiset.nodup_cons.mpr ⟨by
    simp only [Multiset.mem_cons,Sum.inl.injEq,not_or]
    exact ⟨hxy,six_disjoint i b P hp hx⟩,Multiset.nodup_cons.mpr ⟨six_disjoint i b P hp hy,hh⟩⟩

lemma interior_congr (w : CompactWeights) (p : Level) (f g : CompactTree FourNames → ℝ)
    (e : ∀ P, (CompactTree.fork p P).forward p → CompactTree.forestLabels P = sixLabels →
      f (.fork p P) = g (.fork p P)) :
    (observedFour p).run w p [4,5] f = (observedFour p).run w p [4,5] g := by
  let h (T : CompactTree FourNames) := if T.orderedForks ∧ T.labels = sixLabels then g T else f T
  have ho : (observedFour p).orderedForks := by
    simp [observedFour,indexedFork,indexedForest,originalArm,CompactTree.twig,CompactTree.orderedForks,
      CompactTree.orderedForest]
  refine Eq.trans (b := (observedFour p).run w p [4,5] h) ?_ ?_
  · apply Spine.at_congr
    intro P
    apply Spine.at_congr
    intro R
    simp only [CompactTree.run,h]
    split
    next hh =>
      have hi := forward _ _ (Deletion.from_strict hh.1)
      exact e R ⟨le_rfl,hi.2⟩ hh.2
    · rfl
  · apply run_congr (keep := fun _ => False) w (fun _ _ => id) p _ ho
    intro V hv _ hl
    exact ite_eq_left ⟨hv,hl⟩

end
end SKSharp.Heat.Sites
