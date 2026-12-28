module
public import HeatTwoInside
public import KSitesPlacementPrice
public import PlacementPairFrame

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

open SKSharp.Scalar

variable [Fintype O] {u v : Level} {l b c d : Level}

abbrev placementClock (clock : WeakClock D) (mass : VarianceClockMassTransport D) :=
  let h := CompactRow.trialVarianceClock_properties D clock
  placementVariationClock D mass.2.2.2.1 h.1 h.2.1.monotone

theorem placementClock_continuous (clock : WeakClock D) (mass : VarianceClockMassTransport D) :
    Continuous (placementClock D clock mass) :=
  ((continuous_subtype_val.add mass.2.2.2.1).add
    (continuous_subtype_val.comp (CompactRow.trialVarianceClock_properties D clock).1)).div_const 3

theorem placementClock_mass (clock : WeakClock D) (mass : VarianceClockMassTransport D) :
    (placementClock D clock mass).measure.real univ ≤ 1 := by
  rw [variation_mass]
  have hh (x : Level) : placementClock D clock mass x ∈ Icc (0:ℝ) 1 := by
    have hq : (x:ℝ)∈Icc (0:ℝ) 1 := x.property
    have hφ := (varianceMap D x).property
    have hc : cdf D x∈Icc (0:ℝ) 1 := ⟨Paper.parisiCDF_nonneg _ _, Paper.parisiCDF_le_one _ _⟩
    unfold placementClock
    rw [placementVariationClock_at]
    constructor <;> linarith only [hq.1,hq.2,hφ.1,hφ.2,hc.1,hc.2]
  exact sub_le_self _ (hh ⊥).1 |>.trans (hh ⊤).2

def panelCoefficient (Q : CompactRow n) (a₀ b₀ : O) (A : Labels) (R : Route (Name O)) (σ : Times) :=
  R.multiplier (CompactWeights.ofFree D.s (freeMeasure D)) σ *
    scalarFactor Q D.profile.val (pair a₀ b₀) A (R.tree.retimeClocks σ)

def panelCap (Q : CompactRow n) (A : Labels) (R : Route (Name O)) (Y Z : CompactTree (Name O)) :=
  let β := Real.sqrt Q.scalarRate
  let u := scalarMovingSlopeCap β Y.size Y.size * 3
  let v := scalarMovingSlopeCap β Z.size Z.size * 3
  4*((4:ℝ)^R.draws.length*(R.draws.map Draw.coefficientCap).prod)*
    cumulantRectangleCap (scalarArmRectangleCap u v) A.card

set_option maxHeartbeats 2200000 in
theorem panelCoefficient_rectangle (hn : 0<n) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (a₀ b₀ : O) (hab : a₀≠b₀) (A : Labels) (R : Route (Name O))
    (σ : Times) {E F G : CompactForest (Name O)} {Y Z : CompactTree (Name O)}
    (he : R.tree=scalarTwoArms S p E F G Y Z)
    (h : SplitSlots u v p S E F G Y Z)
    (hNames : R.tree.labels=(active A).val) (hlb : l≤b) (hcd : c≤d)
    (hOrder : ∀ x∈Icc l b, ∀ y∈Icc c d, Deletion.Ordered 0
      (R.tree.retimeClocks (pairTimes σ u v x y))) :
    let Q := CompactRow.ofTrial D hn hρ clock
    let L := placementClock D clock mass
    Rectangle L L (panelCap Q A R Y Z) (fun x y => panelCoefficient D Q a₀ b₀ A R
      (pairTimes σ u v (clampLevel l b x) (clampLevel c d y))) := by
  intro Q L
  have hφ := CompactRow.trialVarianceClock_properties D clock
  have hc (x y : Level) (hxy : x≤y) :
      |(Q.levelClock y:ℝ)-Q.levelClock x|≤3*(L y-L x) := by
    rw [show Q.levelClock=varianceMap D from CompactRow.ofTrial_levelClock D hn hρ clock]
    exact varianceMap_le_placementVariationClock D mass.2.2.2.1 hφ.1 hφ.2.1.monotone hxy
  have hK := scalarFactor_symbolicTwoArms_rectangle Q D.profile.val a₀ b₀ hab A L L 3 3
    (by norm_num) (by norm_num) hc hc σ u v p h.pu h.pv S E F G Y Z h.fixed h.left h.mid h.right
    h.ut h.vu h.tv h.uu (by rw [←he]; exact hNames) l b c d hlb hcd (by rw [←he]; exact hOrder)
  rw [←he] at hK
  exact draws_mul_rectangle D hφ.1 hφ.2.1 mass σ u v l b c d R.draws _ _ hK

end
end SKSharp.Heat.Sites
