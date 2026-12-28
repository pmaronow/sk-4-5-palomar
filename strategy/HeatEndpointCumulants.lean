module
public import HeatEndpointTests
public import RowCumulant

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace SKSharp.Cavity
noncomputable section

theorem cumulant_tendsto {K : Type*} {l : Filter K} {m : K → ScalarMoment} {M : ScalarMoment}
    (A : Labels) (h : ∀ b U, U ⊆ A → Tendsto (fun k => m k b U) l (𝓝 (M b U))) :
    Tendsto (fun k => cumulant (m k) A) l (𝓝 (cumulant M A)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    simp only [cumulant_eq (m _) A,cumulant_eq M A]
    apply (h true A (Finset.Subset.refl _)).sub
    apply tendsto_finsetSum
    intro S hS
    have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have hL : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hs,(Finset.mem_erase.mp hS).1⟩
    exact (ih S hL (fun b U hu => h b U (hu.trans hs))).mul (h false _ Finset.sdiff_subset)

theorem cumulant_measurable {K : Type*} [MeasurableSpace K] {m : K → ScalarMoment}
    (A : Labels) (h : ∀ b U, U ⊆ A → Measurable (fun k => m k b U)) :
    Measurable (fun k => cumulant (m k) A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    simp only [cumulant_eq (m _) A]
    apply (h true A (Finset.Subset.refl _)).sub
    apply Finset.measurable_sum
    intro S hS
    have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have hL : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hs,(Finset.mem_erase.mp hS).1⟩
    exact (ih S hL (fun b U hu => h b U (hu.trans hs))).mul (h false _ Finset.sdiff_subset)

end
end SKSharp.Cavity

namespace SKSharp.Heat.TreeTests
noncomputable section

open CompactShape Cavity

variable {K : Type*} {l : Filter K} {X : Type}

def mul (F G : TreeTests l X) : TreeTests l X where
  grid k t := F.grid k t * G.grid k t
  limit t := F.limit t * G.limit t
  measurable k t := (F.measurable k t).mul (G.measurable k t)
  bounded m := by
    obtain ⟨C,hC,hF⟩ := F.bounded m
    obtain ⟨B,hB,hG⟩ := G.bounded m
    refine ⟨C*B,mul_nonneg hC hB,fun k t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hF k t ht) (hG k t ht) (norm_nonneg _) hC
  converge t _ _ hq := (F.converge t hq).mul (G.converge t hq)

def scalarCumulant (M : Bool → Labels → TreeTests l X) (A : Labels) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ k t U, U ⊆ A → |(M true U).grid k t| ≤ C)
    (h₀ : ∀ k t U, U ⊆ A → |(M false U).grid k t| ≤ 1) : TreeTests l X where
  grid k t := cumulant (fun b U => (M b U).grid k t) A
  limit t := cumulant (fun b U => (M b U).limit t) A
  measurable k t := cumulant_measurable A (fun b U _ => (M b U).measurable k t)
  bounded _ := by
    refine ⟨(2:ℝ)^((A.card+1)^2)*C,by positivity,fun k t _ => ?_⟩
    have h := abs_cumulant_le (fun b U => (M b U).grid k t) hC (fun U hU => h₁ k t U hU) (fun U hU => h₀ k t U hU)
    simpa only [Real.norm_eq_abs,mul_comm] using h
  converge t _ _ hq := cumulant_tendsto A (fun b U _ => (M b U).converge t hq)

end
end SKSharp.Heat.TreeTests
