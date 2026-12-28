module
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open QuantitativePaper
open scoped BigOperators

namespace SKUpper.Marked.IncidentSpatial

open private incidentMask_iff_edge incident_edge_variance_at_one
  from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

theorem incidentSelected_sum_eqV4 (D : Trial) (color : Fin 2) (F : Edge ((D.N-1)+2) → ℝ) :
    (∑ e, if incidentMask D color e then F e else 0) =
      ∑ i : Fin (D.N-1), F (sourceEdge D color i) := by
  classical
  let S := (Finset.univ : Finset (Fin (D.N-1))).image (sourceEdge D color)
  have hmem (e : Edge ((D.N-1)+2)) : e ∈ S ↔ incidentMask D color e = true := by
    simp only [S,Finset.mem_image,Finset.mem_univ,true_and,incidentMask_iff_edge]
  have hinj : Function.Injective (sourceEdge D color) := by
    intro i j hij
    exact Fin.ext (congrArg (fun e : Edge ((D.N-1)+2) => e.val.1.val) hij)
  calc
    _ = ∑ e ∈ S, if incidentMask D color e then F e else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro e _ he
      exact ite_eq_right (mt (hmem e).mpr he)
    _ = ∑ e ∈ S, F e := by
      apply Finset.sum_congr rfl
      intro e he
      exact ite_eq_left ((hmem e).mp he)
    _ = _ := by
      change (∑ e ∈ (Finset.univ : Finset (Fin (D.N-1))).image (sourceEdge D color), F e) = _
      rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]

theorem incidentSelected_fullVarianceV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin (D.N-1)) :
    (incidentOnlyRow D ζ color 1).bondVar (sourceEdge D color i) = incidentVariance D / (D.N-1 : ℕ) :=
  incident_edge_variance_at_one D ζ color i

end SKUpper.Marked.IncidentSpatial
