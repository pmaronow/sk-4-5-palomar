module
public import SX.Long.Statements.Common

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Topology

namespace SKSharp.Long
noncomputable section
open UpperFlank

theorem across_and {P Q : Row → ℝ → Prop} (hP : Across P) (hQ : Across Q) :
    Across (fun d t => P d t ∧ Q d t) := by
  intro β hβ K R hR
  obtain ⟨a,i,ha,hi,hp⟩ := hP β hβ K R hR
  obtain ⟨b,j,hb,hj,hq⟩ := hQ β hβ K R hR
  refine ⟨max a b,max i j,ha.trans (le_max_left _ _),hi.trans (le_max_left _ _),?_⟩
  filter_upwards [hp,hq] with n pn qn
  intro d e f g s t ht
  have hL : 1 ≤ logSize n := upperLogSize_ge_one n
  have hL' := zero_le_one.trans hL
  have h : 0 ≤ max a b := zero_le_one.trans (ha.trans (le_max_left _ _))
  exact ⟨pn d e f g s t ((mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_left i j)) (Real.rpow_nonneg hL' _) h).trans ht),
    qn d e f g s t ((mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_right i j)) (Real.rpow_nonneg hL' _) h).trans ht)⟩

theorem across_mono {P Q : Row → ℝ → Prop} (hP : Across P)
    (h : ∀ d t, P d t → Q d t) : Across Q := by
  intro β hβ K R hR
  obtain ⟨a,i,ha,hi,hp⟩ := hP β hβ K R hR
  refine ⟨a,i,ha,hi,?_⟩
  filter_upwards [hp] with n hn
  exact fun d e f g s t ht => h d t (hn d e f g s t ht)

theorem across_one : Across (fun _ t => 1 ≤ t) := by
  intro β _ K R _
  refine ⟨1,0,le_rfl,le_rfl,.of_forall fun _ _ _ _ _ _ _ ht => ?_⟩
  simpa using ht

end
end SKSharp.Long
