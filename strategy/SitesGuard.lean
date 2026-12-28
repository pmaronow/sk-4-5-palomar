module
public import SitesClipped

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

def guarded :=
  if T.labels.Nodup then
    if T.shareLeaf (mark i false) (mark i true) then 0
    else scalarFactor Q D.profile.val L {i} T * clipped D ht G i T
  else 0

lemma guarded_stable :
    Rearranged.Stable (guarded Q D ht G L i) := by
  intro T U e
  unfold guarded
  rw [← e.labels]
  by_cases h : T.labels.Nodup
  · rw [ite_eq_left h,ite_eq_left h]
    have hc : scalarFactor Q D.profile.val L {i} T = scalarFactor Q D.profile.val L {i} U :=
      cumulant_congr (fun b A _ => e.m_eq h Q D.profile.val L b A)
    simp only [e.share,hc,clipped_rearranged D ht G i T U e h]
  · rw [ite_eq_right h,ite_eq_right h]

lemma guarded_admissible [Fintype O] (hL : ∀ z, |L z| ≤ 1) :
    Admissible (guarded Q D ht G L i) := by
  have h := (scalar_admissible Q D.profile.val L hL {i}).mul (clipped_admissible D ht G i)
  constructor
  · intro t
    simp only [guarded,labels_realize,shareLeaf_realize]
    by_cases hn : (shapeLabels t).Nodup
    · simp only [ite_eq_left hn]
      by_cases hs : coincide (mark i false) (mark i true) t
      · simp only [ite_eq_left hs]; exact measurable_const
      · simp only [ite_eq_right hs]; exact h.meas t
    · simp only [ite_eq_right hn]; exact measurable_const
  · obtain ⟨C,hC,hg⟩ := h.bdd
    refine ⟨C,hC,fun T => ?_⟩
    unfold guarded
    split_ifs
    · simpa
    · exact hg _
    · simpa

lemma guarded_ready [Fintype O] (hL : ∀ z, |L z| ≤ 1) :
    Deletion.Ready (guarded Q D ht G L i) := by
  have h := guarded_admissible Q D ht G L i hL
  refine ⟨guarded_stable Q D ht G L i, fun t => (h.meas t).comp measurable_snd, fun _ => ?_⟩
  obtain ⟨C,hC,hg⟩ := h.bdd
  exact ⟨C,hC,fun t _ => hg t⟩

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

lemma guarded_run (hl : T.labels = (emptyNames O).val) (ho : T.orderedForks) :
    linearResponse D ht Q G L T i =
      T.run (.ofFree D.s (freeMeasure D)) 0 [mark i false,mark i true] (guarded Q D ht G L i) := by
  have he : tags (marks (O := O)) {i} = [mark i false,mark i true] := by simp [tags,marks]
  unfold linearResponse
  rw [← he]
  apply run_congr _ (avoids_old {i}) 0 T ho
  intro V hv _ hh
  rw [hl,tags_labels] at hh
  have hn : V.labels.Nodup := hh.symm ▸ (active (O := O) {i}).nodup
  rw [guarded,ite_eq_left hn,clipped_ordered D ht G i _ (Deletion.from_strict hv)]

end
end SKSharp.Heat.Sites
