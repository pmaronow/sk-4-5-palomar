module
public import HeatSKOneRow
public import HeatStateIso
public import HeatProduct

@[expose] public section

open Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper Signed

theorem coordinate_covariance {S I : Type} [Fintype S] [Fintype I] [DecidableEq I] (F : I → FiniteStateField S)
    (a : I → ℝ) (σ τ : S) :
    finiteStateSpectralCovariance (coordinateMap F a) σ τ = ∑ i, (a i)^2 * F i σ * F i τ := by
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro i _
  rw [← EuclideanSpace.basisFun_apply,coordinateMap_basis]
  simp only [PiLp.smul_apply,smul_eq_mul]
  ring

theorem fieldIso_covariance {S T I : Type} [Fintype S] [Fintype T] [Fintype I] [DecidableEq I] (e : S ≃ T)
    (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (σ τ : T) :
    finiteStateSpectralCovariance ((fieldIsoMap e).comp L) σ τ =
      finiteStateSpectralCovariance L (e.symm σ) (e.symm τ) := by
  simp only [finiteStateSpectralCovariance,ContinuousLinearMap.comp_apply,fieldIsoMap_apply]

theorem productEdge_covariance {S T I J : Type} [Fintype S] [Fintype T] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (M : FiniteStateGaussianInput J →L[ℝ] FiniteStateField T) (σ τ : S×T) :
    finiteStateSpectralCovariance (productEdge L M) σ τ =
      finiteStateSpectralCovariance L σ.1 τ.1 + finiteStateSpectralCovariance M σ.2 τ.2 := by
  have h : productEdge L M = finiteStateGaussianSumMap (leftField.comp L) (rightField.comp M) := rfl
  rw [h,finiteStateSpectralCovariance_sumMap]
  rfl

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {X : Type}

def spinProduct (n : ℕ) : Configuration (n+1) ≃ Configuration n × Bool :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).symm.trans (Equiv.prodComm _ _)

@[simp] theorem spinProduct_apply (σ : Configuration (n+1)) :
    spinProduct n σ = (restConfiguration σ,σ (Fin.last n)) := rfl

@[simp] theorem spinProduct_symm_apply (z : Configuration n × Bool) :
    (spinProduct n).symm z = Fin.snoc z.1 z.2 := rfl

def oldVectorFeature (i : Coord (n+1)) : FiniteStateField (Configuration n) :=
  WithLp.toLp 2 (fun σ => feature i (Fin.snoc σ false))

def oldAmplitude (j : ℕ) (i : Coord (n+1)) : ℝ :=
  if i = .inl (Fin.last n) then 0 else Real.sqrt (P.variance false j i)

def scalarAmplitude (j : ℕ) : ℝ := Real.sqrt (P.variance false j (.inl (Fin.last n)))

def scalarFeature (_ : Unit) : FiniteStateField Bool := WithLp.toLp 2 Paper.spinSign

def oldCascade (obs : X → Configuration n → ℝ) : Cascade (Configuration n) (Coord (n+1)) X where
  energy := fun _ => 0
  observation := obs
  mass := P.mass
  mass_one := rfl
  mass_pos := P.mass_pos
  edge j := coordinateMap oldVectorFeature (P.oldAmplitude j)

def scalarCascade (obs : X → Bool → ℝ) : Cascade Bool Unit X where
  energy := fun _ => 0
  observation := obs
  mass := P.mass
  mass_one := rfl
  mass_pos := P.mass_pos
  edge j := coordinateMap scalarFeature (fun _ => P.scalarAmplitude j)

theorem edge_zero_endpoint (obs : X → Configuration (n+1) → ℝ) (j : ℕ) :
    (P.actualCascade obs 0).edge j = coordinateMap vectorFeature (fun i => Real.sqrt (P.variance false j i)) := by
  change (P.rowClock obs).edge j 0 = _
  simp only [Clock.edge,rowClock,Clock.affine,affineVariance,sub_zero,one_mul,zero_mul,add_zero]
  rfl

theorem restFeature_eq {i : Coord (n+1)} (hi : i ≠ .inl (Fin.last n))
    (hno : ∀ E, i = .inr (some E) → ¬incident E) (σ : Configuration (n+1)) :
    oldVectorFeature i (restConfiguration σ) = feature i σ := by
  rcases i with i | e
  · have hi' : i ≠ Fin.last n := fun he => hi (congrArg Sum.inl he)
    have hs : Fin.snoc (α := fun _ => Bool) (restConfiguration σ) false i = σ i := by
      conv_lhs => rw [← Fin.castSucc_castPred i hi',Fin.snoc_castSucc]
      exact congrArg σ (Fin.castSucc_castPred i hi')
    change Paper.spinSign (Fin.snoc (α := fun _ => Bool) (restConfiguration σ) false i) = Paper.spinSign (σ i)
    rw [hs]
  · cases e with
    | none => rfl
    | some E =>
      have h₁ := edge_first_ne_last E
      have h₂ : E.val.2 ≠ Fin.last n := hno E rfl
      have hs (j : Fin (n+1)) (h : j ≠ Fin.last n) :
          Fin.snoc (α := fun _ => Bool) (restConfiguration σ) false j = σ j := by
        conv_lhs => rw [← Fin.castSucc_castPred j h,Fin.snoc_castSucc]
        exact congrArg σ (Fin.castSucc_castPred j h)
      change Paper.spinSign (Fin.snoc (α := fun _ => Bool) (restConfiguration σ) false E.val.1) *
        Paper.spinSign (Fin.snoc (α := fun _ => Bool) (restConfiguration σ) false E.val.2) =
        Paper.spinSign (σ E.val.1)*Paper.spinSign (σ E.val.2)
      rw [hs _ h₁,hs _ h₂]

theorem independent_covariance (old : X → Configuration n → ℝ) (last : X → Bool → ℝ) (j : ℕ)
    (σ τ : Configuration (n+1)) :
    finiteStateSpectralCovariance ((P.actualCascade (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) 0).edge j) σ τ =
      finiteStateSpectralCovariance ((P.oldCascade old).edge j) (restConfiguration σ) (restConfiguration τ) +
        finiteStateSpectralCovariance ((P.scalarCascade last).edge j) (σ (Fin.last n)) (τ (Fin.last n)) := by
  rw [P.edge_zero_endpoint]
  change finiteStateSpectralCovariance _ σ τ = finiteStateSpectralCovariance (coordinateMap oldVectorFeature (P.oldAmplitude j))
    (restConfiguration σ) (restConfiguration τ) + finiteStateSpectralCovariance (coordinateMap scalarFeature (fun _ => P.scalarAmplitude j)) _ _
  rw [coordinate_covariance,coordinate_covariance,coordinate_covariance]
  let scalar := P.scalarAmplitude j ^ 2 * Paper.spinSign (σ (Fin.last n)) * Paper.spinSign (τ (Fin.last n))
  have hu : (∑ i : Unit, P.scalarAmplitude j ^ 2 * scalarFeature i (σ (Fin.last n)) * scalarFeature i (τ (Fin.last n))) = scalar := by
    simp [scalar,scalarFeature]
  rw [hu]
  let F (i : Coord (n+1)) := (Real.sqrt (P.variance false j i))^2 * vectorFeature i σ * vectorFeature i τ
  let G (i : Coord (n+1)) := (P.oldAmplitude j i)^2 * oldVectorFeature i (restConfiguration σ) * oldVectorFeature i (restConfiguration τ)
  change (∑ i, F i) = (∑ i, G i) + scalar
  have hterm (i : Coord (n+1)) : F i = G i + if i = .inl (Fin.last n) then scalar else 0 := by
    by_cases hi : i = .inl (Fin.last n)
    · subst i
      simp [F,G,oldAmplitude,scalar,scalarAmplitude,vectorFeature,feature]
    · simp only [F,G,oldAmplitude,ite_eq_right hi,add_zero]
      by_cases he : ∃ E : Edge (n+1), i = .inr (some E) ∧ incident E
      · obtain ⟨E,rfl,hE⟩ := he
        simp [variance,hE]
      · have hno (E : Edge (n+1)) (h : i = .inr (some E)) : ¬incident E := fun hh => he ⟨E,h,hh⟩
        rw [restFeature_eq hi hno,restFeature_eq hi hno]
        rfl
  simp_rw [hterm,Finset.sum_add_distrib]
  congr 1
  simp

private theorem cascade_eq {S I X : Type} [Fintype S] [Fintype I] {d d' : Cascade S I X}
    (he : d.energy = d'.energy) (ho : d.observation = d'.observation) (hm : d.mass = d'.mass)
    (hL : d.edge = d'.edge) : d = d' := by
  cases d
  cases d'
  simp_all

theorem independent_product (old : X → Configuration n → ℝ) (last : X → Bool → ℝ)
    (j : ℕ) (u : ℝ) (A : Tree X j) (hu : j = 0 → u = 1) :
    (P.actualCascade (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) 0).value j u A 0 =
      (P.oldCascade old).value j u A 0 * (P.scalarCascade last).value j u A 0 := by
  let d := P.actualCascade (fun x z => old x (restConfiguration z)*last x (z (Fin.last n))) 0
  let e := spinProduct n
  let p := (P.oldCascade old).product (P.scalarCascade last)
  have hc (m : ℕ) (σ τ : Configuration n × Bool) :
      finiteStateSpectralCovariance (p.edge m) σ τ = finiteStateSpectralCovariance ((d.restate e).edge m) σ τ := by
    change finiteStateSpectralCovariance (productEdge ((P.oldCascade old).edge m) ((P.scalarCascade last).edge m)) σ τ =
      finiteStateSpectralCovariance ((fieldIsoMap e).comp (d.edge m)) σ τ
    rw [productEdge_covariance,fieldIso_covariance]
    have h := (P.independent_covariance old last m (e.symm σ) (e.symm τ)).symm
    have hσ := e.apply_symm_apply σ
    have hτ := e.apply_symm_apply τ
    change (restConfiguration (e.symm σ),e.symm σ (Fin.last n)) = σ at hσ
    change (restConfiguration (e.symm τ),e.symm τ (Fin.last n)) = τ at hτ
    have hσ₁ : restConfiguration (e.symm σ) = σ.1 := congrArg Prod.fst hσ
    have hσ₂ : e.symm σ (Fin.last n) = σ.2 := congrArg Prod.snd hσ
    have hτ₁ : restConfiguration (e.symm τ) = τ.1 := congrArg Prod.fst hτ
    have hτ₂ : e.symm τ (Fin.last n) = τ.2 := congrArg Prod.snd hτ
    simpa only [hσ₁,hσ₂,hτ₁,hτ₂] using h
  have ho : (d.restate e).observation = p.observation := by
    funext x σ
    have hσ := e.apply_symm_apply σ
    change (restConfiguration (e.symm σ),e.symm σ (Fin.last n)) = σ at hσ
    change old x (restConfiguration (e.symm σ))*last x (e.symm σ (Fin.last n)) = old x σ.1*last x σ.2
    have h₁ : restConfiguration (e.symm σ) = σ.1 := congrArg Prod.fst hσ
    have h₂ : e.symm σ (Fin.last n) = σ.2 := congrArg Prod.snd hσ
    rw [h₁,h₂]
  have hp : (d.restate e).reedge p.edge = p.observe (d.restate e).observation := by
    refine cascade_eq (d := (d.restate e).reedge p.edge) (d' := p.observe (d.restate e).observation) ?_ rfl rfl rfl
    funext σ
    change (0:ℝ) = 0+0
    rw [zero_add]
  have hv : (d.restate e).value j u A 0 = p.value j u A 0 := by
    rw [← (d.restate e).reedge_value p.edge hc, hp, ho]
    rfl
  have hstate := d.restate_value e j u A 0
  rw [_root_.map_zero] at hstate
  have hprod := (P.oldCascade old).product_value (P.scalarCascade last) rfl j u A hu 0 0
  have hz : productField (0 : FiniteStateField (Configuration n)) (0 : FiniteStateField Bool) = 0 := by
    simp only [productField,_root_.map_zero,zero_add]
  rw [hz] at hprod
  exact hstate.symm.trans (hv.trans hprod)

end SKRow.Schedule
end
end SKSharp.Heat
