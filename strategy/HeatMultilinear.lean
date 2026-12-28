module
public import HeatPrune

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.Cascade
noncomputable section

open FourPapersCommon Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]

def changeMark (d : Cascade S I X) (x : X) (f : S → ℝ) : Cascade S I X :=
  d.observe (Function.update d.observation x f)

@[simp] theorem changeMark_self (d : Cascade S I X) (x : X) (f : S → ℝ) :
    (d.changeMark x f).observation x = f := Function.update_self _ _ _

theorem changeMark_other (d : Cascade S I X) {x y : X} (h : y ≠ x) (f : S → ℝ) :
    (d.changeMark x f).observation y = d.observation y := Function.update_of_ne h _ _

theorem value_change_absent (d : Cascade S I X) (x : X) (f : S → ℝ) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hx : x ∉ labels n A) (H : FiniteStateField S) :
    (d.changeMark x f).value n u A H = d.value n u A H := by
  apply d.value_observe_congr _ _ n u A _ H
  intro y hy
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  exact d.changeMark_other hyx f

variable [Nonempty S]

theorem value_edge_integrable (d : Cascade S I X) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hu : n = 0 → u = 1) (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (H : FiniteStateField S) :
    Integrable (fun z => d.value n u A (H+L z)) (stdGaussian (FiniteStateGaussianInput I)) :=
  integrable_average L (d.potential_lipschitz n) (d.value_control n u A hu).1 (d.value_control n u A hu).2 H

theorem value_change_sum {E : Type*} [Fintype E] (d : Cascade S I X) (x : X)
    (f : E → S → ℝ) (c : E → ℝ) (n : ℕ) (u : ℝ) (A : Tree X n)
    (hx : (labels n A).count x = 1) (H : FiniteStateField S) :
    (d.changeMark x (fun σ => ∑ i, c i*f i σ)).value n u A H =
      ∑ i, c i*(d.changeMark x (f i)).value n u A H := by
  let U := fun σ => ∑ i, c i*f i σ
  induction n generalizing u H with
  | zero =>
    change Multiset X at A
    change A.count x = 1 at hx
    let B := A.erase x
    have hm : x ∈ A := Multiset.count_pos.mp (by rw [hx]; decide)
    have hA : x ::ₘ B = A := Multiset.cons_erase hm
    have hB : x ∉ B := Multiset.count_eq_zero.mp (by rw [show B = A.erase x from rfl,count_erase_self]; exact Nat.sub_eq_zero_of_le hx.le)
    have hp (F : S → ℝ) (σ : S) :
        (B.map (fun y => (d.changeMark x F).observation y σ)).prod = (B.map (fun y => d.observation y σ)).prod := by
      have hmap (y : X) (hy : y ∈ B) : (d.changeMark x F).observation y σ = d.observation y σ := by
        have hyx : y ≠ x := fun h => hB (h ▸ hy)
        exact congrFun (d.changeMark_other hyx F) σ
      rw [Multiset.map_congr rfl hmap]
    rw [← hA]
    simp only [value_zero,map_cons,prod_cons,changeMark_self,hp]
    change (∑ σ, Real.exp (H σ+d.energy σ) * (U σ*(B.map (fun y => d.observation y σ)).prod)) =
      ∑ i, c i*(∑ σ, Real.exp (H σ+d.energy σ) * (f i σ*(B.map (fun y => d.observation y σ)).prod))
    simp only [U,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  | succ n ih =>
    let v := d.mass n
    have hv : n = 0 → v = 1 := fun h => by rw [show v = d.mass n from rfl,h,d.mass_one]
    let P := d.potential (n+1) H
    let E (F : S → ℝ) (B : Tree X n) := average (d.edge n) ((d.changeMark x F).value n v B) H
    have edgeChange (B : Tree X n) (hB : (labels n B).count x = 1) :
        E U B = ∑ i, c i*E (f i) B := by
      have hf (Y : FiniteStateField S) : (d.changeMark x U).value n v B Y =
          ∑ i, c i*(d.changeMark x (f i)).value n v B Y := ih v B hB Y
      unfold E average
      simp only [hf]
      rw [integral_finsetSum _ (fun i _ => ?_)]
      · simp only [integral_const_mul]
      · exact ((d.changeMark x (f i)).value_edge_integrable n v B hv (d.edge n) H).const_mul _
    have edgeAbsent (B : Tree X n) (hB : x ∉ labels n B) (F : S → ℝ) : E F B = E U B := by
      apply congrArg (fun g => average (d.edge n) g H)
      funext Y
      exact (d.value_change_absent x F n v B hB Y).trans (d.value_change_absent x U n v B hB Y).symm
    have nodeAbsent (B : Tree X (n+1)) (hB : x ∉ labels (n+1) B) (F : S → ℝ) (w : ℝ) :
        node P (E F) v w B = node P (E U) v w B :=
      (d.value_change_absent x F (n+1) w B hB H).trans (d.value_change_absent x U (n+1) w B hB H).symm
    change node P (E U) v u A = ∑ i, c i*node P (E (f i)) v u A
    induction A using Multiset.induction_on generalizing u with
    | empty => simp at hx
    | cons B A ihA =>
      have hh : (labels n B).count x + (labels (n+1) A).count x = 1 := by
        simpa only [labels,cons_bind,count_add] using hx
      simp only [node_cons]
      by_cases hb : (labels n B).count x = 0
      · have ha : (labels (n+1) A).count x = 1 := by omega
        rw [ihA (u-v) ha,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [edgeAbsent B (Multiset.count_eq_zero.mp hb) (f i)]
        ring
      · have ha : (labels (n+1) A).count x = 0 := by omega
        have hb' : (labels n B).count x = 1 := by omega
        rw [edgeChange B hb',Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [nodeAbsent A (Multiset.count_eq_zero.mp ha) (f i) (u-v)]
        ring

omit [Nonempty S] in
theorem observation_stateSum (f : S → ℝ) (σ : S) :
    f σ = ∑ τ, f τ * (if σ = τ then (1:ℝ) else 0) := by
  classical
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ h
    simp [h.symm]
  · simp

theorem value_change_stateSum (d : Cascade S I X) (x : X) (f : S → ℝ) (n : ℕ) (u : ℝ)
    (A : Tree X n) (hx : (labels n A).count x = 1) (H : FiniteStateField S) :
    (d.changeMark x f).value n u A H =
      ∑ σ, f σ*(d.changeMark x (fun τ => if τ = σ then 1 else 0)).value n u A H := by
  rw [← d.value_change_sum x (fun σ τ => if τ = σ then 1 else 0) f n u A hx H]
  exact congrArg (fun g => (d.changeMark x g).value n u A H) (funext (observation_stateSum f))

end
end SKSharp.Heat.Cascade
