module
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
public import SKUpper.MarkedAdapters.CompensatingFieldHeatV3

@[expose] public section
noncomputable section
open MeasureTheory Filter Set QuantitativePaper
open scoped Topology
namespace SKUpper.Marked

inductive PartialVarianceDirection
  | incident
  | clock

namespace PartialVarianceDirection

def row (c : PartialVarianceDirection) (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (x : ℝ) : CascadeRow ((D.N-1)+2) :=
  match c with
  | .incident => incidentOnlyRow D ζ color x
  | .clock => compensatingOnlyRow D ζ color x

theorem admissible (c : PartialVarianceDirection) (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :
    AdmissibleRow (c.row D ζ color x) := by
  have hr := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1
  have h := hr ζ
  have hx := hr (sourceAxis ζ color x)
  cases c with
  | incident => exact ⟨h.1,h.2.1,hx.2.2.1,h.2.2.2⟩
  | clock => exact ⟨h.1,h.2.1,h.2.2.1,hx.2.2.2⟩

theorem row_at (c : PartialVarianceDirection) (D : Trial) (ζ : SourceParameters) (color : Fin 2) :
    c.row D ζ color (ζ color) = twoProbeRow D ζ := by
  have axis : sourceAxis ζ color (ζ color : ℝ) = ζ := by
    unfold sourceAxis sourceParameter
    rw [projIcc_of_mem _ (ζ color).property,Function.update_eq_self]
  cases c <;> simp only [row,incidentOnlyRow,compensatingOnlyRow,axis]

def profile (c : PartialVarianceDirection) (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (X : RawTreeTest D) (j : ℕ) (x : ℝ) : ℝ :=
  let M := sourceMesh X.history.original
  rowTestValue D (M.row (c.row D ζ color x) j) (M.tree X.history.original j) X.test

theorem profile_value_limit (c : PartialVarianceDirection) (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    (X : RawTreeTest D) (x : ℝ) :
    Tendsto (fun j => c.profile D ζ color X j x) atTop
      (𝓝 (rowTestValue D (c.row D ζ color x) X.history.original X.test)) :=
  rounded_spin_test_value D X.history.original X.test _ (c.admissible D K tag domain ζ color x)
    (sourceMesh X.history.original)

def score (c : PartialVarianceDirection) (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (X : RawTreeTest D) (A : AddressedSource D X.history) (x : ℝ) : ℝ :=
  let evaluate := fun (factors : List (RawTreeTest D)) =>
    (factors.map fun Y => rowTestValue D (c.row D ζ color x) Y.history.original Y.test).prod
  match c with
  | .incident => incidentVariance D / 2 * sourceEvaluationFor X A
      (sourcePairTest D color (fun _ => sourceRestOverlap D)) evaluate
  | .clock => -(incidentVariance D / 2) * sourceEvaluationFor X A
      (sourcePairTest D color (fun q _ _ => extendedMean D q)) evaluate

def FiniteScoreControl (c : PartialVarianceDirection) : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
    let F := c.profile D ζ color X
    (∀ j, DifferentiableOn ℝ (F j) (Icc 0 1) ∧ ContinuousOn (profileSlope F j) (Icc 0 1)) ∧
    ∃ B : ℝ, ∀ j x, x ∈ Icc (0:ℝ) 1 → ‖profileSlope F j x‖ ≤ B

def RetainedScores (c : PartialVarianceDirection) : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
    ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
    profileSlopeLimit (c.profile D ζ color X) (c.score D ζ color X A)

theorem treeHeat (c : PartialVarianceDirection) (finite : c.FiniteScoreControl) (scores : c.RetainedScores)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D) (hk : 0 < X.arity)
    (A : AddressedSource D X.history) (hA : CanonicalAppendGeometry A) :
    HasDerivWithinAt (fun x => rowTestValue D (c.row D ζ color x) X.history.original X.test)
      (c.score D ζ color X A (ζ color)) (Icc 0 1) (ζ color) := by
  obtain ⟨reg,B,bd⟩ := finite D K tag domain ζ color X hk
  have limit := scores D K tag domain ζ color X hk A hA
  exact NumeratorCovariance.hasDerivWithinAt_of_bounded_slope_limits _ _ _ _ B
    (fun j x hx => ((reg j).1 x hx).hasDerivWithinAt) (fun j => (reg j).2) bd
    (fun x _ => c.profile_value_limit D K tag domain ζ color X x) limit.1 limit.2 (ζ color).property

end PartialVarianceDirection

abbrev ClockNormalizedFiniteScoreControlV4 : Prop := PartialVarianceDirection.clock.FiniteScoreControl
abbrev ClockNormalizedRetainedScoresV4 : Prop := PartialVarianceDirection.clock.RetainedScores
abbrev IncidentNormalizedFiniteScoreControlV4 : Prop := PartialVarianceDirection.incident.FiniteScoreControl
abbrev IncidentNormalizedRetainedScoresV4 : Prop := PartialVarianceDirection.incident.RetainedScores

theorem incidentTreeHeatFromProfilesV4 (finite : PartialVarianceDirection.incident.FiniteScoreControl)
    (scores : PartialVarianceDirection.incident.RetainedScores) : IncidentBondVarianceTreeHeatV3Statement := by
  intro D K tag domain ζ color X hk A hA
  have h := PartialVarianceDirection.incident.treeHeat finite scores D K tag domain ζ color X hk A hA
  simp only [PartialVarianceDirection.score,PartialVarianceDirection.row_at] at h
  have eq (Y : RawTreeTest D) : rowTestValue D (twoProbeRow D ζ) Y.history.original Y.test = Y.value ζ := rfl
  simpa only [PartialVarianceDirection.row,eq] using h

theorem clockTreeHeatFromProfilesV4 (finite : PartialVarianceDirection.clock.FiniteScoreControl)
    (scores : PartialVarianceDirection.clock.RetainedScores) : CompensatingClockRawTreeHeatV3Statement := by
  intro D K tag domain ζ color X hk A hA
  have h := PartialVarianceDirection.clock.treeHeat finite scores D K tag domain ζ color X hk A hA
  simp only [PartialVarianceDirection.score,PartialVarianceDirection.row_at] at h
  have eq (Y : RawTreeTest D) : rowTestValue D (twoProbeRow D ζ) Y.history.original Y.test = Y.value ζ := rfl
  simpa only [PartialVarianceDirection.row,eq] using h

end SKUpper.Marked
