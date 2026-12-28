module
public import HeatMultilinear
public import HeatSplit

@[expose] public section

open Multiset MeasureTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Cascade
noncomputable section

open FourPapersCommon Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]

def stateIndicator (σ τ : S) : ℝ := if τ = σ then 1 else 0

omit [Fintype S] in
theorem stateIndicator_apply (σ τ : S) : stateIndicator σ τ = if τ = σ then 1 else 0 := rfl

theorem changeMark_comm (d : Cascade S I X) {x y : X} (hxy : x ≠ y) (f g : S → ℝ) :
    (d.changeMark x f).changeMark y g = (d.changeMark y g).changeMark x f := by
  unfold changeMark observe
  simp only
  rw [Function.update_comm hxy]

def pairValue (d : Cascade S I X) (x y : X) (σ τ : S) (n : ℕ) (u : ℝ)
    (B : Tree X n) (H : FiniteStateField S) : ℝ :=
  ((d.changeMark x (stateIndicator σ)).changeMark y (stateIndicator τ)).value n u B H

variable [Nonempty S]

theorem value_change_pair_stateSum (d : Cascade S I X) {x y : X} (hxy : x ≠ y) (f g : S → ℝ)
    (n : ℕ) (u : ℝ) (B : Tree X n) (hx : (labels n B).count x = 1) (hy : (labels n B).count y = 1)
    (H : FiniteStateField S) :
    ((d.changeMark x f).changeMark y g).value n u B H =
      ∑ σ, ∑ τ, f σ*g τ*d.pairValue x y σ τ n u B H := by
  rw [(d.changeMark x f).value_change_stateSum y g n u B hy H]
  simp only [← stateIndicator_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [d.changeMark_comm hxy, (d.changeMark y (stateIndicator τ)).value_change_stateSum x f n u B hx H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [← stateIndicator_apply,pairValue,d.changeMark_comm hxy]
  ring

omit [Nonempty S] in

theorem pairValue_coincident_ne (d : Cascade S I X) {x y : X} (hxy : x ≠ y)
    {σ τ : S} (hst : σ ≠ τ) {n j : ℕ} {B : Tree X n}
    (h : PairAt x y n B j) (hj : j = 0) (u : ℝ) (H : FiniteStateField S) :
    d.pairValue x y σ τ n u B H = 0 := by
  let e := (d.changeMark x (stateIndicator σ)).changeMark y (stateIndicator τ)
  change e.value n u B H = 0
  have hxO : e.observation x = stateIndicator σ := by
    rw [changeMark_other _ hxy,changeMark_self]
  have hyO : e.observation y = stateIndicator τ := changeMark_self _ _ _
  induction h generalizing u H with
  | terminal B hx hy =>
    rw [value_zero]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have h0 : (B.map (fun x => e.observation x ρ)).prod = 0 := by
      apply Multiset.prod_eq_zero
      by_cases hρ : ρ = σ
      · exact Multiset.mem_map.mpr ⟨y,hy,by simp [hyO,stateIndicator,hρ,hst]⟩
      · exact Multiset.mem_map.mpr ⟨x,hx,by simp [hxO,stateIndicator,hρ]⟩
    rw [h0,mul_zero]
  | split B hx hy hs => omega
  | @common n j C A hC hA ih =>
    rw [value_succ,node_cons]
    have h0 : average (e.edge n) (e.value n (e.mass n) C) H = 0 := by
      unfold average
      simp_rw [ih hj,integral_zero]
    rw [h0,zero_mul]

end
end SKSharp.Heat.Cascade
