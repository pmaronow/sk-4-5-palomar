module
public import HeatPrune
public import FourPapersCommon.FiniteGaussianSumLaw
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed

variable {S T I J : Type*} {X : Type} [Fintype S] [Fintype T] [Fintype I] [Fintype J]

def leftField : FiniteStateField S →L[ℝ] FiniteStateField (S×T) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => WithLp.toLp 2 fun σ => H σ.1
      map_add' := by intro H K; ext σ; rfl
      map_smul' := by intro c H; ext σ; rfl }

def rightField : FiniteStateField T →L[ℝ] FiniteStateField (S×T) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => WithLp.toLp 2 fun σ => H σ.2
      map_add' := by intro H K; ext σ; rfl
      map_smul' := by intro c H; ext σ; rfl }

def productField (H : FiniteStateField S) (K : FiniteStateField T) : FiniteStateField (S×T) :=
  leftField H + rightField K

@[simp] theorem productField_apply (H : FiniteStateField S) (K : FiniteStateField T) (σ : S×T) :
    productField H K σ = H σ.1 + K σ.2 := rfl

def productEdge (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (M : FiniteStateGaussianInput J →L[ℝ] FiniteStateField T) :
    FiniteStateGaussianInput (I⊕J) →L[ℝ] FiniteStateField (S×T) :=
  leftField.comp (L.comp finiteGaussianLeft) + rightField.comp (M.comp finiteGaussianRight)

theorem productField_add_edge (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (M : FiniteStateGaussianInput J →L[ℝ] FiniteStateField T) (H : FiniteStateField S)
    (K : FiniteStateField T) (z : FiniteStateGaussianInput (I⊕J)) :
    productField H K + productEdge L M z =
      productField (H+L (finiteGaussianLeft z)) (K+M (finiteGaussianRight z)) := by
  simp only [productField,productEdge,add_apply,ContinuousLinearMap.comp_apply,_root_.map_add]
  abel

theorem average_product (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (M : FiniteStateGaussianInput J →L[ℝ] FiniteStateField T) (H : FiniteStateField S)
    (K : FiniteStateField T) (F : FiniteStateField (S×T) → ℝ)
    (f : FiniteStateField S → ℝ) (g : FiniteStateField T → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ H K, F (productField H K) = f H*g K) :
    average (productEdge L M) F (productField H K) = average L f H * average M g K := by
  let p (z : FiniteStateGaussianInput I) := f (H+L z)
  let q (z : FiniteStateGaussianInput J) := g (K+M z)
  have hp : Continuous p := hf.comp (continuous_const.add L.continuous)
  have hq : Continuous q := hg.comp (continuous_const.add M.continuous)
  unfold average
  simp only [productField_add_edge,hF]
  have hi := hasLaw_finiteGaussianSplit.integral_comp
    ((hp.comp continuous_fst).mul (hq.comp continuous_snd)).aestronglyMeasurable
  change (∫ z, p (finiteGaussianLeft z)*q (finiteGaussianRight z)
      ∂stdGaussian (FiniteStateGaussianInput (I⊕J))) = _
  exact hi.trans (integral_prod_mul p q)

namespace Cascade

def product (d : Cascade S I X) (e : Cascade T J X) : Cascade (S×T) (I⊕J) X where
  energy σ := d.energy σ.1 + e.energy σ.2
  observation x σ := d.observation x σ.1 * e.observation x σ.2
  mass := d.mass
  mass_one := d.mass_one
  mass_pos := d.mass_pos
  edge n := productEdge (d.edge n) (e.edge n)

variable [Nonempty S] [Nonempty T]

theorem product_potential (d : Cascade S I X) (e : Cascade T J X) (h : d.mass = e.mass)
    (n : ℕ) (H : FiniteStateField S) (K : FiniteStateField T) :
    (d.product e).potential n (productField H K) = d.potential n H + e.potential n K := by
  induction n generalizing H K with
  | zero =>
    apply Real.exp_injective
    rw [Real.exp_add,(d.product e).exp_terminal,d.exp_terminal,e.exp_terminal]
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [productField_apply,product,← Real.exp_add]
    congr 1
    ring
  | succ n ih =>
    let v := d.mass n
    have hv : 0 < v := d.mass_pos n
    have he : v = e.mass n := congrFun h n
    apply (mul_right_injective₀ hv.ne')
    apply Real.exp_injective
    change Real.exp (v*(d.product e).potential (n+1) (productField H K)) =
      Real.exp (v*(d.potential (n+1) H+e.potential (n+1) K))
    rw [mul_add,Real.exp_add]
    have hdv (Y : FiniteStateField S) :
        average (d.edge n) (fun y => Real.exp (v*d.potential n y)) Y =
          Real.exp (v*d.potential (n+1) Y) := d.edge_normalizer n Y
    have hev (Y : FiniteStateField T) :
        average (e.edge n) (fun y => Real.exp (v*e.potential n y)) Y =
          Real.exp (v*e.potential (n+1) Y) := he.symm ▸ e.edge_normalizer n Y
    have hpv : average (productEdge (d.edge n) (e.edge n)) (fun y => Real.exp (v*(d.product e).potential n y))
        (productField H K) = Real.exp (v*(d.product e).potential (n+1) (productField H K)) :=
      (d.product e).edge_normalizer n (productField H K)
    rw [← hdv,← hev,← hpv]
    have hf := Real.continuous_exp.comp ((d.potential_contDiff_one n).continuous.const_mul v)
    have hg := Real.continuous_exp.comp ((e.potential_contDiff_one n).continuous.const_mul v)
    exact average_product (d.edge n) (e.edge n) H K _ _ _ hf hg (fun H K => by rw [ih,mul_add,Real.exp_add])

private theorem prod_map_pointwise_mul {A : Type} (f g : A → ℝ) (l : Multiset A) :
    (l.map (fun x => f x*g x)).prod = (l.map f).prod*(l.map g).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih => simp only [map_cons,prod_cons,ih]; ring

theorem product_value (d : Cascade S I X) (e : Cascade T J X) (h : d.mass = e.mass)
    (n : ℕ) (u : ℝ) (A : Tree X n) (hu : n = 0 → u = 1)
    (H : FiniteStateField S) (K : FiniteStateField T) :
    (d.product e).value n u A (productField H K) = d.value n u A H * e.value n u A K := by
  induction n generalizing u H K with
  | zero =>
    simp only [value_zero,product,productField_apply]
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [prod_map_pointwise_mul,show H σ + K τ + (d.energy σ+e.energy τ) =
      (H σ+d.energy σ)+(K τ+e.energy τ) by ring,Real.exp_add]
    ring
  | succ n ih =>
    let v := d.mass n
    have he : e.mass n = v := (congrFun h n).symm
    have hv : n = 0 → v = 1 := fun h => by rw [show v = d.mass n from rfl,h,d.mass_one]
    let E₁ (B : Tree X n) := average (d.edge n) (d.value n v B) H
    let E₂ (B : Tree X n) := average (e.edge n) (e.value n v B) K
    have hE (B : Tree X n) :
        average (productEdge (d.edge n) (e.edge n)) ((d.product e).value n v B) (productField H K) = E₁ B*E₂ B :=
      average_product (d.edge n) (e.edge n) H K _ _ _ (d.value_control n v B hv).1
        (e.value_control n v B hv).1 (ih v B hv)
    rw [value_succ,value_succ,value_succ,product_potential d e h]
    change node (d.potential (n+1) H+e.potential (n+1) K)
      (fun B => average (productEdge (d.edge n) (e.edge n)) ((d.product e).value n v B) (productField H K)) v u A =
      node (d.potential (n+1) H) E₁ v u A *
        node (e.potential (n+1) K) (fun B => average (e.edge n) (e.value n (e.mass n) B) K) (e.mass n) u A
    rw [he]
    simp only [hE,node,mul_add,Real.exp_add,prod_map_pointwise_mul]
    ring

end Cascade
end
end SKSharp.Heat
