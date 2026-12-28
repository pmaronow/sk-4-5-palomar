module
public import SX.EarlyLong.Tests.Seed
public import SX.EarlyLong.Tests.Variation
public import KSitesPlacementPrice
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
public import Mathlib.Analysis.BoundedVariation

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper
open scoped Classical ENNReal

namespace SKSharp.EL
noncomputable section
open Heat Heat.Sites Heat.Cubic Heat.Placement Heat.MarkedNames Heat.Spine Cavity

def PrimitiveStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ c : ℝ, 1 ≤ c ∧ ∀ s : Site, s.D.β = β →
    ∃ P : Level → ℝ, Measurable P ∧ BddAbove (range fun t => |P t|) ∧
      eVariationOn P univ < ⊤ ∧ scalarPrimitiveBV P ≤ c * defect s.D ∧
      ∀ q : Level, prescribedOriginal s.D q → P (varianceMap s.D q) = -s.term 3 q

def VBound (S : Set Level) (f : Level → ℝ) (b : ℝ) : Prop :=
  (∀ q ∈ S, |f q| ≤ b) ∧ eVariationOn f S ≤ ENNReal.ofReal b

abbrev VName := Name (JointName 0)
abbrev vLeft : JointName 0 := (none,false)
abbrev vRight : JointName 0 := (none,true)

structure VRoute where
  i : ℕ
  j : ℕ
  diff : i ≠ j
  pivot : Level
  marks : List (VName × Level)
  template : CombPanel vLeft vRight pivot 0 [] marks {i,j}
  path : Placement.Route VName
  valid : path ∈ routes 0 marks (historyTree vLeft vRight pivot [])
  off : OffPair path.tree pivot {i,j}

namespace VRoute
variable (r : VRoute)

def slot (l : ℕ) : Level := r.path.tree.sharedLevel (markLeft l) (markRight l)

def assignment (σ : Times) (q : Level) : Times :=
  patchTimes {0,r.pivot,1} σ (Function.update id r.pivot q)

def tree (σ : Times) (q : Level) := r.path.tree.retimeClocks (r.assignment σ q)

def cell (σ : Times) : Set Level :=
  physicalInterior ∩ {q | StrictAt 0 (r.tree σ q)}

def weight (s : Site) (σ : Times) (q : Level) : ℝ :=
  r.path.multiplier (.ofFree s.D.s (freeMeasure s.D)) (r.assignment σ q)

def scalar (s : Site) (σ : Times) (q : Level) : ℝ :=
  scalarFactor s.Q s.D.profile.val (pair vLeft vRight) {r.i,r.j} (r.tree σ q)

def physical (s : Site) (σ : Times) (q : Level) : ℝ :=
  endpointProductMoment s.D s.time.1 id (fun _ => 1) {r.i,r.j} (r.tree σ q)

def panel (s : Site) (σ : Times) : Level → ℝ :=
  (r.cell σ).indicator fun q => r.weight s σ q * (r.scalar s σ q * r.physical s σ q)

def value (s : Site) (q : Level) : ℝ :=
  integrateSlots (freeMeasure s.D) (fun σ => r.panel s σ q) r.path.freeSlots id

def charge (s : Site) (σ : Times) : ℝ :=
  (singleForkReplicaDefectV4 s.D (σ (r.slot r.i)) +
    singleForkReplicaDefectV4 s.D (σ (r.slot r.j))) / 2

structure Ready : Prop where
  labels : r.path.tree.labels = (active {r.i,r.j}).val
  unique : r.path.tree.windowForks {r.pivot} = r.pivot ::ₘ 0
  free : ∀ l ∈ ({r.i,r.j} : Labels), r.slot l ∈ r.path.freeSlots
  ordered : ∀ σ : Times, (r.cell σ).OrdConnected
  reads : ∀ (σ : Times) (q : Level) (l : ℕ), l ∈ ({r.i,r.j} : Labels) →
    (r.tree σ q).sharedLevel (markLeft l) (markRight l) = σ (r.slot l) ∧
    ¬(r.tree σ q).shareLeaf (markLeft l) (markRight l)

end VRoute

structure VCut (r : VRoute) (σ : Times) where
  k : ℕ
  stem : Spine VName
  child : Fin k → CompactTree VName
  plug : ∀ q ∈ r.cell σ, r.tree σ q = physicalFork stem q child
  compatible : Compatible child {r.i,r.j} markLeft markRight

namespace VCut
variable {r : VRoute} {σ : Times} (f : VCut r σ)

def uses (a b : Fin f.k) : Prop := TwoUsed f.child markLeft markRight r.i r.j a b

def payoff (s : Site) (l : ℕ) (x y : Configuration s.D.N) : ℝ :=
  overlap s.D.N x y - expectedSelfOverlap s.D (σ (r.slot l))

def cross (s : Site) (a b : Fin f.k) (q q' : Level) : ℝ :=
  twoValue s.D (payoff (r := r) (σ := σ) s) (fun _ => 1) f.stem f.child
    markLeft markRight r.i r.j a b q q'

def square (s : Site) (l : ℕ) (a : Fin f.k) (q : Level) : ℝ :=
  ∑ ζ : SideOutcome s.D.N f.stem, ∫ ω, trialSideMass s.D f.stem ζ ω *
    (compactArm s.D q (f.child a) (armPair s.D f.stem f.child a (markLeft l)
      (markRight l) (payoff (r := r) (σ := σ) s l) ζ) ω)^2 ∂physicalLaw s.D

def energy (s : Site) (a b : Fin f.k) (q : Level) : ℝ :=
  (f.square s r.i a q + f.square s r.j b q) / 2
end VCut

def VariationRowsStatement : Prop :=
  ∀ s : Site, ∃ rows : List VRoute, rows.length ≤ 6 * 22^4 ∧
    ∀ q : Level, physicalInterior.indicator (s.term 3) q =
      (incidentVariance s.D ^ 2 / 8) * ((6:ℝ)⁻¹ * (rows.map fun r => r.value s q).sum)

def VariationCoordinatesStatement : Prop := ∀ r : VRoute, r.Ready

def VariationCutStatement : Prop :=
  ∀ r : VRoute, r.Ready → ∀ σ : Times, (r.cell σ).Nonempty → Nonempty (VCut r σ)

def VariationAmplitudeStatement : Prop :=
  ∀ (s : Site) (r : VRoute), r.Ready → ∀ (σ : Times) (q : Level), q ∈ r.cell σ →
    |r.physical s σ q| ≤ r.charge s σ

def VariationMoveStatement : Prop :=
  ∀ (s : Site) (r : VRoute), r.Ready → ∀ (σ : Times) (f : VCut r σ),
    ∀ x ∈ r.cell σ, ∀ y ∈ r.cell σ, x ≤ y →
      let δ := r.physical s σ y - r.physical s σ x
      ((¬∃ a b, f.uses a b) → δ = 0) ∧ (∀ a b, f.uses a b → δ = f.cross s a b x y)

def VariationEnergyStatement : Prop :=
  ∀ (s : Site) (r : VRoute), r.Ready → ∀ (σ : Times) (f : VCut r σ),
    ∀ a b, f.uses a b → ∀ x ∈ r.cell σ, ∀ y ∈ r.cell σ, x ≤ y →
      |f.cross s a b x y| ≤ f.energy s a b y - f.energy s a b x

def VariationTerminalStatement : Prop :=
  ∀ (s : Site) (r : VRoute), r.Ready → ∀ (σ : Times) (f : VCut r σ),
    ∀ a b, f.uses a b → ∀ x ∈ r.cell σ, f.energy s a b x ∈ Icc 0 (r.charge s σ)

def VariationWeightStatement : Prop :=
  ∀ (s : Site) (r : VRoute), r.Ready → ∀ σ : Times,
    VBound (r.cell σ) (r.weight s σ) (4 * 12^4)

def VariationScalarStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ k : ℝ, 1 ≤ k ∧ ∀ s : Site, s.D.β = β →
    ∀ r : VRoute, r.Ready → ∀ σ : Times, VBound (r.cell σ) (r.scalar s σ) k

def VariationSlotsStatement : Prop :=
  ∀ (s : Site) (r : VRoute), r.Ready →
    (∀ q, Regular (fun σ => r.panel s σ q)) ∧ Regular (r.charge s) ∧
    (∀ σ, 0 ≤ r.charge s σ) ∧
    integrateSlots (freeMeasure s.D) (r.charge s) r.path.freeSlots id ≤ defect s.D

def VariationIntegralStatement : Prop :=
  ∀ (ν : Measure Level) [IsFiniteMeasure ν] (L : List Level)
    (F : Times → Level → ℝ) (G : Times → ℝ) (b : ℝ), 0 ≤ b →
    (∀ q, Regular (fun σ => F σ q)) → Regular G → (∀ σ, 0 ≤ G σ) →
    (∀ σ, VBound univ (F σ) (b * G σ)) →
    VBound univ (fun q => integrateSlots ν (fun σ => F σ q) L id)
      (b * integrateSlots ν G L id)

def VariationSumStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ b : ℝ, 0 ≤ b → ∀ s : Site, s.D.β = β →
    ∀ rows : List VRoute, rows.length ≤ 6 * 22^4 →
    (∀ r ∈ rows, VBound univ (r.value s) (b * defect s.D)) →
    VBound univ (fun q => (incidentVariance s.D ^ 2 / 8) *
      ((6:ℝ)⁻¹ * (rows.map fun r => r.value s q).sum))
      (β^4 * 22^4 * b * defect s.D)

end
end SKSharp.EL
