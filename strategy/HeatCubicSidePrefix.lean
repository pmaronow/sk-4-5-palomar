module
public import HeatCubicArmTests

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal CompactShape CompactTree

variable {X : Type}

def concat : Spine X → Spine X → Spine X
  | .hole, R => R
  | .fork q L S R, V => .fork q L (S.concat V) R

@[simp] theorem concat_plug (S R : Spine X) (T : CompactTree X) :
    (S.concat R).plug T=S.plug (R.plug T) := by
  induction S with
  | hole => rfl
  | fork q L S R ih => simp only [concat,plug,ih]

@[simp] theorem concat_labels (S R : Spine X) : (S.concat R).labels=S.labels+R.labels := by
  induction S with
  | hole => simp only [concat,Spine.labels,zero_add]
  | fork q L S R ih =>
    simp only [concat,Spine.labels,ih]
    ac_rfl

def sidePrefix {n : ℕ} : (S R : Spine X) → SideOutcome n (S.concat R) → SideOutcome n S
  | .hole, _, _ => ()
  | .fork _ _ S _, R, z => (z.1,z.2.1,sidePrefix S R z.2.2)

theorem sidePrefix_measurable {n : ℕ} (S R : Spine X) :
    Measurable (sidePrefix (n := n) S R) := by
  induction S with
  | hole => exact measurable_const
  | fork q L S V ih => exact measurable_fst.prodMk (measurable_snd.fst.prodMk (ih.comp measurable_snd.snd))

set_option backward.isDefEq.respectTransparency false in
theorem trialSideKernel_map_prefix (D : Trial) (S R : Spine X) (ω : Sample D) :
    ((S.concat R).trialSideKernel D ω).map (sidePrefix S R)=S.trialSideKernel D ω := by
  induction S with
  | hole =>
    let _ := R.trialSideKernel_markov D
    change (R.trialSideKernel D ω).map (fun _ => ())=Measure.dirac ()
    rw [Measure.map_const,measure_univ,one_smul]
  | fork q L S V ih =>
    let K := trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2
    let J := trialPathForest D q (forestShapeOf V).1 (forestShapeOf V).2
    let U := (S.concat R).trialSideKernel D
    let U₀ := S.trialSideKernel D
    let _ : IsMarkovKernel K := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel J := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel U := (S.concat R).trialSideKernel_markov D
    let _ : IsMarkovKernel U₀ := S.trialSideKernel_markov D
    change ((K ×ₖ (J ×ₖ U)) ω).map (Prod.map id (Prod.map id (sidePrefix S R)))=(K ×ₖ (J ×ₖ U₀)) ω
    rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.prod_apply,Kernel.prod_apply,
      ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (sidePrefix_measurable S R)),
      ← Measure.map_prod_map _ _ measurable_id (sidePrefix_measurable S R),Measure.map_id,Measure.map_id,ih]

theorem occurs_sidePrefix {n : ℕ} (S R : Spine X) (z : SideOutcome n (S.concat R))
    (x : X) (σ : Configuration n) (h : occursForest x σ S.sideShape (sidePrefix S R z)) :
    occursForest x σ (S.concat R).sideShape z := by
  induction S with
  | hole => exact False.elim h
  | fork q L S V ih =>
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (ih z.2.2 h))

theorem sideSpin_eq_prefix (D : Trial) (S R : Spine X) (hn : (S.concat R).labels.Nodup)
    (ζ : SideOutcome D.N (S.concat R)) {x : X} (hx : x∈S.labels) :
    Cubic.sideSpin D (S.concat R) ζ x=Cubic.sideSpin D S (sidePrefix S R ζ) x := by
  obtain ⟨σ,hσ⟩ := occursForest_exists x S.sideShape (sidePrefix S R ζ) (S.sideShape_labels ▸ hx)
  have hs : S.labels.Nodup := by rw [concat_labels,Multiset.nodup_add] at hn; exact hn.1
  have hn' : (shapeLabels (.fork (S.concat R).sideShape)).Nodup := by
    rw [shapeLabels,(S.concat R).sideShape_labels]
    exact hn
  have hs' : (shapeLabels (.fork S.sideShape)).Nodup := by
    rw [shapeLabels,S.sideShape_labels]
    exact hs
  exact (readName_of_occurs _ _ _ (Multiset.nodup_iff_count_le_one.mp hn' x) (occurs_sidePrefix S R ζ x σ hσ)).trans
    (readName_of_occurs _ _ _ (Multiset.nodup_iff_count_le_one.mp hs' x) hσ).symm

end
end SKSharp.Heat.Spine
