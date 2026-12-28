module
public import HeatGaussianCoords
public import QuantitativePaper.VectorInterpolationKernelTransport

@[expose] public section

open scoped Classical BigOperators

namespace SKSharp.Heat.SKRow
noncomputable section

open FourPapersCommon QuantitativePaper

abbrev Coord (N : ℕ) := Fin N ⊕ Option (Edge N)

def feature {N : ℕ} : Coord N → Configuration N → ℝ
  | .inl i, σ => Paper.spinSign (σ i)
  | .inr none, _ => 1
  | .inr (some E), σ => Paper.spinSign (σ E.val.1)*Paper.spinSign (σ E.val.2)

def vectorFeature {N : ℕ} (i : Coord N) : FiniteStateField (Configuration N) :=
  WithLp.toLp 2 (feature i)

theorem feature_sq {N : ℕ} (i : Coord N) (σ : Configuration N) : feature i σ ^ 2 = 1 := by
  rcases i with i | i
  · exact Paper.spinSign_sq _
  · cases i with
    | none => simp [feature]
    | some E => rw [feature,mul_pow,Paper.spinSign_sq,Paper.spinSign_sq,one_mul]

def incident {n : ℕ} (E : Edge (n+1)) : Prop := E.val.2 = Fin.last n

theorem edge_first_ne_last {n : ℕ} (E : Edge (n+1)) : E.val.1 ≠ Fin.last n := by
  intro h
  exact not_lt_of_ge (Fin.le_last E.val.2) (h ▸ E.property)

def incidentEdge {n : ℕ} (i : Fin n) : Edge (n+1) :=
  ⟨(i.castSucc,Fin.last n),Fin.castSucc_lt_last i⟩

def incidentEquiv (n : ℕ) : Fin n ≃ {E : Edge (n+1) // incident E} where
  toFun i := ⟨incidentEdge i,rfl⟩
  invFun E := E.val.val.1.castPred (edge_first_ne_last E.val)
  left_inv _ := Fin.castPred_castSucc
  right_inv E := Subtype.ext (Subtype.ext (Prod.ext (Fin.castSucc_castPred _ _) E.property.symm))

def restConfiguration {n : ℕ} (σ : Configuration (n+1)) : Configuration n := fun i => σ i.castSucc

def lastProduct {n : ℕ} (σ τ : Configuration (n+1)) : ℝ :=
  Paper.spinSign (σ (Fin.last n))*Paper.spinSign (τ (Fin.last n))

theorem lastProduct_self {n : ℕ} (σ : Configuration (n+1)) : lastProduct σ σ = 1 := by
  rw [lastProduct,← pow_two,Paper.spinSign_sq]

theorem restOverlap_self {n : ℕ} (hn : 0 < n) (σ : Configuration (n+1)) :
    overlap n (restConfiguration σ) (restConfiguration σ) = 1 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [overlap,← pow_two,Paper.spinSign_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact one_div_mul_cancel hn'

theorem incident_sum {n : ℕ} (σ τ : Configuration (n+1)) (b : ℝ) :
    (∑ E : Edge (n+1), (if incident E then b else 0)*feature (.inr (some E)) σ*feature (.inr (some E)) τ) =
      b*lastProduct σ τ * ∑ i : Fin n, Paper.spinSign (σ i.castSucc)*Paper.spinSign (τ i.castSucc) := by
  let f (E : Edge (n+1)) := b*feature (.inr (some E)) σ*feature (.inr (some E)) τ
  have hf (E : Edge (n+1)) :
      (if incident E then b else 0)*feature (.inr (some E)) σ*feature (.inr (some E)) τ =
        if incident E then f E else 0 := by by_cases h : incident E <;> simp [f,h]
  simp_rw [hf]
  rw [← Finset.sum_filter,Finset.sum_subtype (p := incident) _ (fun E => by simp),← (incidentEquiv n).sum_comp]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change b*(Paper.spinSign (σ i.castSucc)*Paper.spinSign (σ (Fin.last n)))*
    (Paper.spinSign (τ i.castSucc)*Paper.spinSign (τ (Fin.last n))) =
    b*(Paper.spinSign (σ (Fin.last n))*Paper.spinSign (τ (Fin.last n)))*
      (Paper.spinSign (σ i.castSucc)*Paper.spinSign (τ i.castSucc))
  ring

def rowRate {n : ℕ} (a b : ℝ) : Coord (n+1) → ℝ
  | .inl i => if i = Fin.last n then a else 0
  | .inr none => 0
  | .inr (some E) => if incident E then b else 0

theorem rowRate_contraction {n : ℕ} (hn : 0 < n) (a α : ℝ) (σ τ : Configuration (n+1)) :
    (∑ i, rowRate a (α/(n:ℝ)) i*feature i σ*feature i τ) =
      lastProduct σ τ * (a+α*overlap n (restConfiguration σ) (restConfiguration τ)) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  have hf : (∑ i : Fin (n+1), rowRate a (α/(n:ℝ)) (.inl i)*feature (.inl i) σ*feature (.inl i) τ) =
      a*lastProduct σ τ := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [rowRate,ite_true,feature,lastProduct]
      ring
    · intro i _ hi
      simp [rowRate,hi]
    · simp
  rw [hf]
  simp only [rowRate,zero_mul,zero_add]
  rw [incident_sum]
  unfold overlap restConfiguration
  field_simp

theorem coordMap_eq_of_basis {N : ℕ} (a : Coord N → ℝ)
    (L : VectorInterpolationInput N →L[ℝ] FiniteStateField (Configuration N))
    (h : ∀ i, L (EuclideanSpace.single i 1) = a i • vectorFeature i) :
    coordinateMap vectorFeature a = L := by
  apply ContinuousLinearMap.ext
  have he : (coordinateMap vectorFeature a).toLinearMap = L.toLinearMap := by
    apply (EuclideanSpace.basisFun (Coord N) ℝ).toBasis.ext
    intro i
    change coordinateMap vectorFeature a (EuclideanSpace.basisFun (Coord N) ℝ i) =
      L (EuclideanSpace.basisFun (Coord N) ℝ i)
    rw [coordinateMap_basis,EuclideanSpace.basisFun_apply,h]
  intro z
  exact congrFun (congrArg DFunLike.coe he) z

theorem field_map (N : ℕ) (c : ℝ) :
    coordinateMap vectorFeature (fun i : Coord N => match i with
      | .inl _ => Real.sqrt c
      | .inr _ => 0) = vectorInterpolationFieldDirection N c := by
  apply coordMap_eq_of_basis
  intro i
  ext σ
  cases i with
  | inl i => exact vectorInterpolationFieldDirection_basis_inl N c i σ
  | inr i => simpa only [zero_smul,PiLp.zero_apply] using vectorInterpolationFieldDirection_basis_inr N c i σ

theorem disorder_map (N : ℕ) (β : ℝ) :
    coordinateMap vectorFeature (fun i : Coord N => match i with
      | .inl _ => 0
      | .inr none => β/Real.sqrt 2
      | .inr (some _) => β/Real.sqrt N) = vectorInterpolationDisorderDirection N β := by
  apply coordMap_eq_of_basis
  intro i
  ext σ
  rcases i with i | i
  · simpa only [zero_smul,PiLp.zero_apply] using vectorInterpolationDisorderDirection_basis_inl N β i σ
  · rw [vectorInterpolationDisorderDirection_basis_inr]
    cases i with
    | none => simp [vectorCompletedSpinCoefficient,vectorFeature,feature]
    | some E => simp [vectorCompletedSpinCoefficient,vectorFeature,feature,mul_assoc]

end
end SKSharp.Heat.SKRow
