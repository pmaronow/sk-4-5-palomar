module
public import SKUpper.MarkedAdapters.IncidentNativeDirectionalJetsV4
public import SKUpper.MarkedAdapters.IncidentStieltjesSpatialJetsV4
public import SKUpper.MarkedAdapters.AddressedLikelihoodRowV4
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace SKUpper.Marked.IncidentSpatial
open private measurable_rowPotential_apply measurable_sourceAddressField addressMeasure_finite from
  SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

theorem fieldAlong_of_clock_eqV4 {m j : ℕ} {R S : CascadeRow m} (hc : R.clock = S.clock)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (l : SpinAddress T) (x : Fin m → ℝ)
    (y : RowRecords m T) (r : Level) : fieldAlong R q T l x y r = fieldAlong S q T l x y r := by
  have hf (a : Level) (w : VectorBrownianSample m) (r : Level) (v : Fin m → ℝ) :
      edgeField R a v w r = edgeField S a v w r := by
    funext j
    simp only [edgeField,hc]
  induction T generalizing x with
  | leaf => rfl
  | fork U V ihU ihV => cases l with
    | inl i => exact ihU i x y.1
    | inr i => exact ihV i x y.2
  | @advance d U ih =>
    simp only [fieldAlong]
    split
    · exact hf _ _ _ _
    · simpa only [hf] using ih l (edgeField R (q (d+1)) x y.1 (q d)) y.2

theorem sourceAddressField_of_clock_eqV4 {m k : ℕ} {R S : CascadeRow m} (hc : R.clock = S.clock)
    (H : HistoryTree k) (a : TreeAddress H.vertices) (g h : Couplings m) (y : RowRecords m H.original.tree) :
    sourceAddressField R H a (g,y) = sourceAddressField S H a (h,y) := by
  unfold sourceAddressField
  split
  · apply fieldAlong_of_clock_eqV4 hc
  · rfl

theorem addressedPotential_basisJetsV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (i : Fin (D.N-1))
    {k : ℕ} (H : HistoryTree k) (y : RowRecords ((D.N-1)+2) H.original.tree)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let S := incidentOnlyRow D ζ color 1
    let R := twoProbeRow D ζ
    let z := gaussianSelectedScale (incidentMask D color) (ζ color : ℝ) g
    let e := sourceEdge D color i
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let ν := addressMeasure D H.skeleton
    let x := fun a => sourceAddressField R H a (WithLp.ofLp g,y)
    let Q := fun u : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => ∫ a, rowPotential S (WithLp.ofLp u) a.2 (x a) ∂ν
    let F := sourceIncidentFeature D color i
    let m := fun a => sourceConditionalMean R (WithLp.ofLp g) a.2 (x a) F
    let J := fun a => 1-cdf D a.2*(m a)^2-
      ∫ r in Ioi a.2, sourceFutureSquare R (WithLp.ofLp g) a.2 r (x a) F ∂freeMeasure D
    ContDiff ℝ 2 Q ∧ fderiv ℝ Q z b = c*(∫ a, m a ∂ν) ∧
      fderiv ℝ (fderiv ℝ Q) z b b = c^2*(∫ a, J a ∂ν) := by
  intro S R z e b c ν x Q F m J
  have hR := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 ζ
  have hc (j) : Monotone (S.clock j) := (hR.2.2.2 j).2.1
  let f := fun p : TreeAddress H.vertices × EuclideanSpace ℝ (Edge ((D.N-1)+2)) =>
    rowPotential S (WithLp.ofLp p.2) p.1.2 (x p.1)
  have hx : Measurable x := (measurable_sourceAddressField (R := R) (fun j => (hc j).measurable) H).comp
    (measurable_id.prodMk measurable_const)
  have hm : Measurable f := measurable_rowPotential_apply (fun j => (hc j).measurable)
    ((WithLp.measurable_ofLp 2 _).comp measurable_snd) measurable_fst.snd (hx.comp measurable_fst)
  have h₀ : Integrable (fun a => f (a,0)) ν := by
    have h := AddressedLikelihood.addressedPotential_integrableV4 D S hc rfl H (WithLp.ofLp (p := 2) 0,y)
    convert h using 1
    funext a
    exact congrArg (rowPotential S (WithLp.ofLp (p := 2) 0) a.2)
      (sourceAddressField_of_clock_eqV4 (R := R) (S := S) rfl H a _ _ y)
  obtain ⟨C,hC,hJ⟩ := rowPotential_disorderJetsV4 S hc
  have hJets a : SpatialLogJetsV4 (fun u => f (a,u)) C := hJ a.2 (x a)
  let : IsFiniteMeasure ν := addressMeasure_finite D H.skeleton
  have hi := integral_spatialLogJetsV4 ν f C hC hm hJets h₀
  obtain ⟨g₁,g₂⟩ := directional_integral_spatialLogJetsV4 ν f C hC hm hJets h₀ z b
  have h₁ a : fderiv ℝ (fun u => f (a,u)) z b = c*m a :=
    (selectedPotential_basisJetsV4 D K tag domain ζ color i g a.2 (x a)).1
  have h₂ a : fderiv ℝ (fderiv ℝ (fun u => f (a,u))) z b b = c^2*J a :=
    (selectedPotential_basisJetsV4 D K tag domain ζ color i g a.2 (x a)).2
  refine ⟨hi.1,?_,?_⟩
  · rw [g₁]
    simp_rw [h₁]
    rw [integral_const_mul]
  · rw [g₂]
    simp_rw [h₂]
    rw [integral_const_mul]

end SKUpper.Marked.IncidentSpatial
