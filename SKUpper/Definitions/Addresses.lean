module
public import SKUpper.Definitions.Receiving

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper
open scoped Classical

structure MarkedSkeleton (v k : ℕ) where
  level : Fin (v+1) → Level
  parent : Fin (v+1) → Fin (v+1)
  terminal : Fin k → Fin (v+1)
  rootLevel : level 0 = 0
  rootParent : parent 0 = 0
  parentEarlier : ∀ i, i ≠ 0 → parent i < i ∧ level (parent i) < level i
  ends : ∀ a, level (terminal a) = 1
  continues : ∀ i, level i < 1 → ∃ j, j ≠ 0 ∧ parent j = i
  occupied : ∀ i, level i = 1 → ∃ a, terminal a = i

def outgoingCount {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :=
  (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card +
    (Finset.univ.filter (fun a => T.terminal a = i)).card

def vertexCharge {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (i : Fin (v+1)) :=
  (freeMeasure D).real {T.level i} + ((outgoingCount T i : ℝ)-1)*cdf D (T.level i)

def addressMeasure {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    Measure (Fin (v+1) × Level) :=
  ∑ i : Fin (v+1), (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i) +
    ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map (fun q => (i,q)))

def AddressMassStatement : Prop := ∀ (D : Trial) (v k : ℕ) (T : MarkedSkeleton v k),
  0 < k → (∀ i, 0 ≤ vertexCharge D T i) ∧ (addressMeasure D T).real univ = (k:ℝ)-D.s

structure SourceTests (v k : ℕ) where
  oldPair : Fin k → Fin k → ℝ
  oldFresh : Fin k → (Fin (v+1) × Level) → ℝ
  separate : (Fin (v+1) × Level) → (Fin (v+1) × Level) → ℝ
  same : (Fin (v+1) × Level) → ℝ
  branch : (Fin (v+1) × Level) → Level → ℝ
  independent : Level → ℝ

def sourceEvaluation {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (F : SourceTests v k) :=
  let ω := addressMeasure D T
  (∑ i : Fin k, ∑ j : Fin k, if i=j then 0 else F.oldPair i j) -
  2*(∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω) +
  (∫ a, (∫ b, F.separate a b ∂ω) ∂ω) +
  (∫ a, cdf D a.2 * F.same a ∂ω) +
  (∫ a, (∫ z in Ioi a.2, F.branch a z ∂freeMeasure D) ∂ω) +
  D.s * ∫ z, F.independent z ∂freeMeasure D

def pairedExterior (D : Trial) (π : Measure (Level × Level))
    (strict tied : Level × Level → ℝ) :=
  ∫ z, (D.ρ / multiplierGap D z.2) * (tied z - strict z) ∂π

def PairedExteriorDomain (D : Trial) (π : Measure (Level × Level))
    (strict tied : Level × Level → ℝ) : Prop :=
  IsFiniteMeasure π ∧
  (∀ᵐ z ∂π, z.2 ≤ z.1 ∧ 0 < multiplierGap D z.2 ∧ (z.1 = z.2 → strict z = tied z)) ∧
  Integrable (fun z => (D.ρ / multiplierGap D z.2) * strict z) π ∧
  Integrable (fun z => (D.ρ / multiplierGap D z.2) * tied z) π

end SKUpper
