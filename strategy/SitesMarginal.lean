module
public import SitesRun
public import HeatTrialPairPrices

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

open CompactTree Deletion
variable {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {keep : X → Prop}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

mutual
  theorem keep_member (keep : X → Prop) (x : X) (hx : keep x) (T : CompactTree X)
      (ht : x ∈ T.labels) : ∃ U, T.trimKeep keep = some U := by
    cases T with
    | leaf A =>
      have h : x ∈ A.filter keep := Multiset.mem_filter.mpr ⟨ht,hx⟩
      have he : A.filter keep ≠ 0 := by intro e; rw [e] at h; contradiction
      exact ⟨_,by rw [trimKeep,ite_eq_right he]⟩
    | fork p l =>
      rw [trim_fork]
      exact has_branch (keep_forest_member keep x hx l ht) p
  termination_by structural T

  theorem keep_forest_member (keep : X → Prop) (x : X) (hx : keep x) (l : CompactForest X)
      (ht : x ∈ forestLabels l) : l.trimKeep keep ≠ .nil := by
    cases l with
    | nil => contradiction
    | cons t ts =>
      rw [forestLabels,Multiset.mem_add] at ht
      rw [CompactForest.trimKeep]
      rcases ht with h|h
      · obtain ⟨U,hU⟩ := keep_member keep x hx t h
        rw [hU]
        simp
      · cases t.trimKeep keep
        · exact keep_forest_member keep x hx ts h
        · simp
  termination_by structural l
end

theorem common_marginal (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (hμ : μ ∈ scalarFloor Q.floor) (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (M : Finset X) (hm : M.Nonempty) (F : Assignment (Configuration (n+1)) M → ℝ)
    (ho : T.orderedForks) (ho' : U.orderedForks)
    (ht : ∀ x∈M, T.labels.count x=1) (hu : ∀ x∈M, U.labels.count x=1)
    (he : T.trimKeep (fun x => x∈M) = U.trimKeep (fun x => x∈M)) :
    Q.namedEndpoint μ M F T = Q.namedEndpoint μ M F U := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨V,hV⟩ := keep_member (fun z => z ∈ M) x hx T
    (Multiset.count_pos.mp (by rw [ht x hx]; decide))
  exact (Q.trimmed_namedEndpoint μ hμ hν M F T V ho ht hV).trans
    (Q.trimmed_namedEndpoint μ hμ hν M F U V ho' hu (he.symm.trans hV)).symm

end
end SKSharp.Heat.Sites
