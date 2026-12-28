module
public import SKUpper.Assemblies.VI.ReservedClassChoiceTransportV6

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace SKUpper

structure ReservedSkeletonRelabelV7 {u v k l : ℕ} (T : MarkedSkeleton u k) (U : MarkedSkeleton v l) where
  vertex : Fin (u+1) ≃ Fin (v+1)
  spin : Fin k ≃ Fin l
  root : vertex 0 = 0
  parent : ∀ i, vertex (T.parent i) = U.parent (vertex i)
  level : ∀ i, T.level i = U.level (vertex i)
  terminal : ∀ i, vertex (T.terminal i) = U.terminal (spin i)

namespace ReservedSkeletonRelabelV7

variable {u v k l : ℕ} {T : MarkedSkeleton u k} {U : MarkedSkeleton v l} (R : ReservedSkeletonRelabelV7 T U)

def rankEquiv : AddressChoice u ≃ AddressChoice v :=
  R.vertex.sumCongr (R.vertex.prodCongr (Equiv.refl ℝ))

theorem measurable_rankEquiv : Measurable R.rankEquiv := by
  let f := R.vertex
  have hf : Measurable f := measurable_of_finite f
  exact (measurable_inl.comp hf).sumElim
    (measurable_inr.comp ((hf.comp measurable_fst).prodMk measurable_snd))

theorem rankLevel (D : Trial) (b : AddressChoice u) :
    (choiceAddress D T b).2 = (choiceAddress D U (R.rankEquiv b)).2 := by
  cases b with
  | inl i => exact R.level i
  | inr i => rfl

theorem outgoing (i : Fin (u+1)) : outgoingCount T i = outgoingCount U (R.vertex i) := by
  unfold outgoingCount
  congr 1
  · have same (j : Fin (u+1)) :
        (j ≠ 0 ∧ T.parent j = i) ↔ R.vertex j ≠ 0 ∧ U.parent (R.vertex j) = R.vertex i := by
      rw [← R.root, ← R.parent]
      simp only [Equiv.apply_eq_iff_eq, ne_eq]
    have hs : Finset.map R.vertex.toEmbedding (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)) =
        Finset.univ.filter (fun j => j ≠ 0 ∧ U.parent j = R.vertex i) := by
      ext j
      obtain ⟨a,rfl⟩ := R.vertex.surjective j
      simpa only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply,
        Equiv.apply_eq_iff_eq, exists_eq_right] using same a
    rw [← hs, Finset.card_map]
  · have hs : Finset.map R.spin.toEmbedding (Finset.univ.filter (fun j => T.terminal j = i)) =
        Finset.univ.filter (fun j => U.terminal j = R.vertex i) := by
      ext j
      obtain ⟨a,rfl⟩ := R.spin.surjective j
      have h : (T.terminal a = i) ↔ U.terminal (R.spin a) = R.vertex i := by
        rw [← R.terminal, Equiv.apply_eq_iff_eq]
      simpa only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply,
        Equiv.apply_eq_iff_eq, exists_eq_right] using h
    rw [← hs, Finset.card_map]

theorem addressRankMeasure_map (D : Trial) :
    (SKUpper.addressRankMeasure D T).map R.rankEquiv = SKUpper.addressRankMeasure D U := by
  unfold SKUpper.addressRankMeasure
  rw [Measure.map_finset_sum' R.measurable_rankEquiv.aemeasurable]
  rw [← Equiv.sum_comp R.vertex]
  apply Finset.sum_congr rfl
  intro i _
  have fibers :
      {w : ℝ | legalAddress T (i,freeQuantile D w)} =
      {w : ℝ | legalAddress U (R.vertex i,freeQuantile D w)} := by
    ext w
    simp only [mem_ofPred_eq, legalAddress, R.level, R.parent]
  have hf : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice u)) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hg := R.measurable_rankEquiv
  rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg,
    Measure.map_map hg hf, fibers, R.outgoing, R.level]
  rfl

end ReservedSkeletonRelabelV7

def ReservedSkeletonRelabelV7.moveTransport {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) : ReservedMoveTransportV6 D H J where
  name := R.spin
  rank := R.rankEquiv
  measurableRank := R.measurable_rankEquiv
  rankLaw := R.addressRankMeasure_map D
  levels := .of_forall (R.rankLevel D)

end SKUpper
