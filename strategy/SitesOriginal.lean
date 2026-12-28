module
public import SitesPointwise
public import SitesMarginal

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

def original (G : (O → Configuration (n+1)) → ℝ) : CompactTree (Name O) → ℝ :=
  endpointValue Q.physicalModel μ Q.floor id (fun t _ σ => G (old (readName t σ)))

theorem original_nonneg (G : (O → Configuration (n+1)) → ℝ) (hG : ∀ z, 0 ≤ G z)
    (T : CompactTree (Name O)) : 0 ≤ original Q μ G T :=
  integral_nonneg (fun _ => hG _)

theorem physical_error (F : (O → Configuration n) → ℝ) (G : (O → Configuration (n+1)) → ℝ)
    (L : (O → Bool) → ℝ) (A : Labels) (T : CompactTree (Name O)) :
    |Q.W μ F L false A ∅ T - restored Q μ G A T| ≤
      markedLoss Q A.card * original Q μ (errorTest Q F G) T := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold CompactRow.W restored original endpointValue
  dsimp only
  rw [← integral_const_mul,← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans (integral_mono Integrable.of_finite Integrable.of_finite ?_)
  intro σ
  simp only [fullObservable,lastPart,Bool.false_eq_true,ite_false,Finset.prod_empty,mul_one]
  exact marked_error Q F G A _ _

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

abbrev emptyNames (O : Type) [Fintype O] := active (O := O) ∅
abbrev oldName (x : O) : emptyNames O := ⟨.inl x,active_original ∅ x⟩

lemma avoids_old (A : Labels) (x : Name O) (h : x ∈ tags marks A) : x ∉ emptyNames O := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl <;> simp [emptyNames]

lemma old_once {U : CompactTree (Name O)} {A : Labels} (hU : U.labels = (active (O := O) A).val) :
    ∀ x ∈ emptyNames O, U.labels.count x = 1 := by
  intro x hx
  rw [hU]
  have e := active_mono (O := O) (Finset.empty_subset A) hx
  exact @Multiset.count_eq_one_of_mem (Name O) (Classical.decEq _) x (active A).val (active A).nodup e

theorem original_marginal [Nonempty O] (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (G : (O → Configuration (n+1)) → ℝ) {A : Labels} {T U : CompactTree (Name O)}
    (ht : T.labels = (emptyNames O).val) (ho : T.orderedForks) (hu : U.orderedForks)
    (he : U.trimKeep (fun x => x ∈ emptyNames O) = T.trimKeep (fun x => x ∈ emptyNames O))
    (hU : U.labels = (active (O := O) A).val) :
    original Q μ G U = original Q μ G T :=
  common_marginal Q μ hμ hν (emptyNames O) ⟨_,active_original ∅ (Classical.arbitrary O)⟩
    (fun z => G (fun o => z (oldName o))) hu ho (old_once hU) (old_once ht) he

end
end SKSharp.Heat.Sites
