module
public import HeatTree
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed

variable {S T I J : Type*} {X : Type} [Fintype S] [Fintype T] [Fintype I] [Fintype J]

def fieldIsoMap (e : S ≃ T) : FiniteStateField S →L[ℝ] FiniteStateField T :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => WithLp.toLp 2 fun τ => H (e.symm τ)
      map_add' := by intro H K; ext τ; rfl
      map_smul' := by intro c H; ext τ; rfl }

@[simp] theorem fieldIsoMap_apply (e : S ≃ T) (H : FiniteStateField S) (τ : T) :
    fieldIsoMap e H τ = H (e.symm τ) := rfl

theorem average_eq_of_covariance [DecidableEq I] [DecidableEq J]
    (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (M : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (h : ∀ σ τ, finiteStateSpectralCovariance L σ τ = finiteStateSpectralCovariance M σ τ)
    (F : FiniteStateField S → ℝ) (hF : Measurable F) (H : FiniteStateField S) :
    average L F H = average M F H := by
  have hl := (finiteStateGaussianRawKernel_apply L H)
  have hm := (finiteStateGaussianRawKernel_apply M H)
  have he := finiteStateGaussianRawKernel_eq_of_spectral_covariance L M h H
  rw [hl,hm] at he
  unfold average
  rw [← integral_map (by fun_prop : Measurable (fun z => H+L z)).aemeasurable hF.aestronglyMeasurable,
    ← integral_map (by fun_prop : Measurable (fun z => H+M z)).aemeasurable hF.aestronglyMeasurable,he]

namespace Cascade

def restate (d : Cascade S I X) (e : S ≃ T) : Cascade T I X where
  energy := d.energy ∘ e.symm
  observation x := d.observation x ∘ e.symm
  mass := d.mass
  mass_one := d.mass_one
  mass_pos := d.mass_pos
  edge n := (fieldIsoMap e).comp (d.edge n)

def reedge (d : Cascade S I X) (L : ℕ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) : Cascade S J X where
  energy := d.energy
  observation := d.observation
  mass := d.mass
  mass_one := d.mass_one
  mass_pos := d.mass_pos
  edge := L

variable [Nonempty S] [Nonempty T]

theorem restate_potential (d : Cascade S I X) (e : S ≃ T) (n : ℕ) (H : FiniteStateField S) :
    (d.restate e).potential n (fieldIsoMap e H) = d.potential n H := by
  induction n generalizing H with
  | zero =>
    apply Real.exp_injective
    rw [(d.restate e).exp_terminal,d.exp_terminal]
    simp only [restate,fieldIsoMap_apply,Function.comp_def]
    exact e.symm.sum_comp (fun σ : S => Real.exp (H σ+d.energy σ))
  | succ n ih =>
    have hv := d.mass_pos n
    apply mul_right_injective₀ hv.ne'
    apply Real.exp_injective
    have hn := (d.restate e).edge_normalizer n (fieldIsoMap e H)
    have hd := d.edge_normalizer n H
    change Real.exp (d.mass n*(d.restate e).potential (n+1) (fieldIsoMap e H)) = _
    rw [← hd]
    refine hn.symm.trans ?_
    unfold average
    change (∫ z, Real.exp (d.mass n*(d.restate e).potential n (fieldIsoMap e H+fieldIsoMap e (d.edge n z)))
      ∂stdGaussian (FiniteStateGaussianInput I)) = _
    simp only [← _root_.map_add,ih]

theorem restate_value (d : Cascade S I X) (e : S ≃ T) (n : ℕ) (u : ℝ)
    (A : Tree X n) (H : FiniteStateField S) :
    (d.restate e).value n u A (fieldIsoMap e H) = d.value n u A H := by
  induction n generalizing u H with
  | zero =>
    simp only [value_zero,restate,fieldIsoMap_apply,Function.comp_def]
    exact e.symm.sum_comp (fun σ : S => Real.exp (H σ+d.energy σ)*(A.map (fun x => d.observation x σ)).prod)
  | succ n ih =>
    rw [value_succ,value_succ,restate_potential]
    change node (d.potential (n+1) H) _ (d.mass n) u A = node (d.potential (n+1) H) _ (d.mass n) u A
    congr 1
    funext B
    unfold average
    change (∫ z, (d.restate e).value n (d.mass n) B (fieldIsoMap e H+fieldIsoMap e (d.edge n z))
      ∂stdGaussian (FiniteStateGaussianInput I)) = _
    simp only [← _root_.map_add,ih]

theorem reedge_potential [DecidableEq I] [DecidableEq J]
    (d : Cascade S I X) (L : ℕ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (h : ∀ n σ τ, finiteStateSpectralCovariance (L n) σ τ = finiteStateSpectralCovariance (d.edge n) σ τ)
    (n : ℕ) (H : FiniteStateField S) : (d.reedge L).potential n H = d.potential n H := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    have hv := d.mass_pos n
    apply mul_right_injective₀ hv.ne'
    apply Real.exp_injective
    have hn := (d.reedge L).edge_normalizer n H
    have hd := d.edge_normalizer n H
    change Real.exp (d.mass n*(d.reedge L).potential (n+1) H) = _
    rw [← hd]
    refine hn.symm.trans ?_
    change average (L n) (fun y => Real.exp (d.mass n*(d.reedge L).potential n y)) H = _
    simp only [ih]
    exact average_eq_of_covariance (L n) (d.edge n) (h n) _
      ((d.potential_lipschitz n).continuous.const_mul _).measurable.exp H

theorem reedge_value [DecidableEq I] [DecidableEq J]
    (d : Cascade S I X) (L : ℕ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (h : ∀ n σ τ, finiteStateSpectralCovariance (L n) σ τ = finiteStateSpectralCovariance (d.edge n) σ τ)
    (n : ℕ) (u : ℝ) (A : Tree X n) (H : FiniteStateField S) : (d.reedge L).value n u A H = d.value n u A H := by
  induction n generalizing u H with
  | zero => rfl
  | succ n ih =>
    rw [value_succ,value_succ,reedge_potential d L h]
    change node (d.potential (n+1) H) _ (d.mass n) u A = node (d.potential (n+1) H) _ (d.mass n) u A
    congr 1
    funext B
    change average (L n) ((d.reedge L).value n (d.mass n) B) H = _
    simp only [show (d.reedge L).value n (d.mass n) B = d.value n (d.mass n) B from funext (ih _ B)]
    have hui : n=0 → d.mass n=1 := fun h => h.symm ▸ d.mass_one
    exact average_eq_of_covariance (L n) (d.edge n) (h n) _
      (d.value_control n (d.mass n) B hui).1.measurable H

end Cascade
end
end SKSharp.Heat
