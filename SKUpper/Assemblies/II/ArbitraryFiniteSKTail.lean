module
public import QuantitativeFollowup.StandardSKAnisotropicRecursion
public import QuantitativeFollowup.AnisotropicFiniteMeasureAgreement
public import QuantitativeFollowup.AnisotropicFiniteNodeResponse
public import QuantitativePaper.VectorMeasureGradient
public import QuantitativePaper.VectorFiniteConditionalKernel
public import QuantitativePaper.VectorMeasureSpinLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped BigOperators InnerProductSpace NNReal

namespace SKUpper

private theorem standardSKDisorderCompression_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (standardSKDisorderCompression (n := n)) := by
  intro p
  let c := Real.sqrt (2/(n : ℝ))/2
  let z := p.2 / (c * (n : ℝ))
  let ω : AnisotropicDisorder n := WithLp.toLp 2
    (fun e => (standardSKCouplingEquiv n e).elim p.1 (fun _ => z))
  have hraw : standardSKRawDisorder ω = (p.1, fun _ : Fin n => z) := by
    apply Prod.ext
    · funext e
      change (standardSKCouplingEquiv n ⟨e.1,e.2.le⟩).elim p.1 (fun _ => z) = p.1 e
      simp [standardSKCouplingEquiv, e.2]
    · funext i
      change (standardSKCouplingEquiv n ⟨(i,i),le_rfl⟩).elim p.1 (fun _ => z) = z
      simp [standardSKCouplingEquiv]
  refine ⟨ω, ?_⟩
  rw [standardSKDisorderCompression, hraw, goeCompression]
  apply Prod.ext
  · rfl
  · change goeDiagonalTrace n (p.1, fun _ : Fin n => z) = p.2
    rw [goeDiagonalTrace_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change c * ((n : ℝ) * z) = p.2
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hc : 0 < c := by
      dsimp [c]
      positivity
    dsimp only [z]
    field_simp

theorem vectorMeasureTailPotential_scheme_eq_finite {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) :
    vectorMeasureTailPotential (Paper.parisiSchemeMeasure s) β t q p =
      vectorTailRecursion s β t q p (k+2) := by
  obtain ⟨ω,rfl⟩ := standardSKDisorderCompression_surjective hn p
  funext x
  rw [← standardSKAnisotropicMeasureTailPotential _ β t hβ ht,
    anisotropicMeasureTailPotential_scheme_eq_finite]
  exact standardSKAnisotropicTailRecursion s β t hβ ht q (k+2) ω x

theorem vectorMeasureGradient_scheme_eq_finite {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) :
    vectorMeasureGradient (Paper.parisiSchemeMeasure s) β t q p x =
      gradient (vectorTailRecursion s β t q p (k+2)) x := by
  rw [vectorMeasureGradient_eq_gradient _ β t ht.le,
    vectorMeasureTailPotential_scheme_eq_finite hn s β t hβ ht]

theorem vectorMeasureTailPotential_scheme_at_node {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (i : ℕ) (hi : i ≤ k+2)
    (p : Couplings n × ℝ) :
    vectorMeasureTailPotential (Paper.parisiSchemeMeasure s) β t (anisotropicSchemeNode s i hi) p =
      vectorRecursion s β t p (k+2-i) := by
  obtain ⟨ω,rfl⟩ := standardSKDisorderCompression_surjective hn p
  funext x
  rw [← standardSKAnisotropicMeasureTailPotential _ β t hβ ht,
    anisotropicMeasureTailPotential_scheme_eq_finite]
  change anisotropicFiniteTailPotential (standardSKAnisotropicModel n β t hβ ht) s
    (anisotropicSchemeNode s i hi) (anisotropicParameterPoint ω x) = _
  rw [anisotropicFiniteTailPotential_node _ s i hi]
  exact standardSKAnisotropicFinitePotential s β t hβ ht _ (by omega) ω x

theorem vectorMeasureGradient_scheme_at_node {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (i : ℕ) (hi : i ≤ k+2)
    (p : Couplings n × ℝ) (x : Field n) :
    vectorMeasureGradient (Paper.parisiSchemeMeasure s) β t (anisotropicSchemeNode s i hi) p x =
      gradient (vectorRecursion s β t p (k+2-i)) x := by
  rw [vectorMeasureGradient_eq_gradient _ β t ht.le,
    vectorMeasureTailPotential_scheme_at_node hn s β t hβ ht]

theorem vectorMeasureDrift_scheme_eq_finite {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) :
    vectorMeasureDrift (n := n) (Paper.parisiSchemeMeasure s) β t ht.le =
      vectorFiniteDrift s β t := by
  funext r p x
  unfold vectorMeasureDrift vectorFiniteDrift vectorFiniteTailGradient
  rw [vectorMeasureGradient_scheme_eq_finite hn s β t hβ ht]

theorem vectorMeasureDriftData_scheme_eq_finite {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) :
    vectorMeasureDriftData (n := n) (Paper.parisiSchemeMeasure s) β t ht.le =
      vectorFiniteDriftData s β t ht.le := by
  unfold vectorMeasureDriftData vectorFiniteDriftData
  congr 1
  exact vectorMeasureDrift_scheme_eq_finite hn s β t hβ ht

theorem vectorMeasureState_scheme_eq_finite {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (r : ℝ≥0) :
    vectorMeasureState (n := n) (Paper.parisiSchemeMeasure s) β t ht.le r =
      vectorFiniteState s β t ht.le r := by
  unfold vectorMeasureState vectorFiniteState
  rw [vectorMeasureDriftData_scheme_eq_finite hn s β t hβ ht]

theorem vectorMeasureJointState_scheme_eq_finite {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (r : ℝ≥0) :
    vectorMeasureJointState (n := n) (Paper.parisiSchemeMeasure s) β t ht.le r =
      vectorFiniteJointState s β t ht.le r := by
  funext sample
  unfold vectorMeasureJointState vectorFiniteJointState
  rw [vectorMeasureState_scheme_eq_finite hn s β t hβ ht]

theorem vectorMeasure_transition_condExp_scheme {n k : ℕ} (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (i : ℕ) (hi : i ≤ k+1)
    (F : VectorState n → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) :
    (vectorDisorderBrownianMeasure n)[
      (fun sample => F (vectorMeasureJointState (Paper.parisiSchemeMeasure s) β t ht.le
        (s.q (i+1)).toNNReal sample)) | vectorBrownianFiltration n (s.q i).toNNReal]
      =ᵐ[vectorDisorderBrownianMeasure n]
      fun sample => ∫ y, F y ∂vectorProfileKernel s β t i
        (vectorMeasureJointState (Paper.parisiSchemeMeasure s) β t ht.le (s.q i).toNNReal sample) := by
  simp_rw [vectorMeasureJointState_scheme_eq_finite hn s β t hβ ht]
  exact vectorFinite_transition_condExp s β t hβ ht i hi F hF B hB

end SKUpper
