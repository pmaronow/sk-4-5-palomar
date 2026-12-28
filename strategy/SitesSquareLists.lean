module
public import WeakClock
public import SitesSquarePrice
public import SidesSingle

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (a : Fin 4 → O) (T : CompactTree (Name O)) (H : (O → Configuration n) → ℝ)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)

open SKSharp.Moving

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
  {s t : Y → Level} {w J₀ T₀ J₁ T₁ P : ℝ} {m : ℕ}

def pairProjection (D : Trial) (p q : Level) (w : ℝ) (m : ℕ) :=
  projectedSidePair D p q (localPower D q w m)

lemma mass_majorant (χ : Measure Y) [IsFiniteMeasure χ] :
    Majorant χ (fun _ => (1:ℝ)) (χ.real univ) :=
  ⟨_,integrable_const _,by rw [integral_const,smul_eq_mul,mul_one],
    .of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩

omit [IsFiniteMeasure χ] in
lemma base_cost (hh : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀) :
    Majorant χ (fun z => squareCost D (s z) (fun _ => 1)) (2*(T₀+J₀)) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (SKUpper.oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  refine ((hT.add hJ).scale (by norm_num : (0:ℝ) ≤ 2)).mono (.of_forall fun z => ?_)
  dsimp only [Pi.add_apply]
  rw [square_cost D hh ht (s z) (memLp_const (1:ℝ))]
  simp only [one_mul,(covarianceForm_longitudinal D hh ht (s z)).2.2,le_refl]

omit [IsFiniteMeasure χ] in
lemma pair_cost (hh : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hT : Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) w m ω * V D (s z) ω ∂law D) T₁)
    (hJ : Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) w m ω *
      covarianceForm D (s z) (Path.x D (s z) ω) ω ∂law D) J₁) :
    Majorant χ (fun z => squareCost D (s z) (pairProjection D (s z) (t z) w m)) (2*(T₁+J₁)) := by
  refine ((hT.add hJ).scale (by norm_num : (0:ℝ) ≤ 2)).mono (.of_forall fun z => ?_)
  exact (square_cost D hh ht _ (projectedSidePair_power D (s z) (t z) w m).bounded.1).le

include hN in
theorem four_factor
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.originalThermal D.profile.val (fun _ => 1)
      (delta (id : Fin 4 → Fin 4)) (starTree id (s z))) (4*(2*(T₀+J₀) + squareOffset n*χ.real univ)) := by
  have h := base_cost D (by omega) hρ.1 hT hJ
  have h₁ := (mass_majorant χ).scale (show 0 ≤ squareOffset n from sq_nonneg _)
  refine ((h.add h₁).scale (by norm_num : (0:ℝ) ≤ 4)).mono (.of_forall fun z => ?_)
  simp only [Pi.add_apply,mul_one]
  exact unweighted_square D id hn hN hρ clock Function.injective_id (s z)

include hN in
theorem six_factor (hw : 0 < w) (he : siteStep n w ≤ 1)
    (hT : Majorant χ (fun z => ∫ ω, V D (s z) ω ∂law D) T₀)
    (hJ : Majorant χ (fun z => SKUpper.longitudinal D (s z)) J₀)
    (hV : Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) w m ω * V D (s z) ω ∂law D) T₁)
    (hK : Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) w m ω *
      covarianceForm D (s z) (Path.x D (s z) ω) ω ∂law D) J₁)
    (hP : Majorant χ (fun z => replicaMoment D (t z) w m) P) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.originalThermal D.profile.val
      (onSide 4 5 (expectedSelfOverlap D (t z)) w m) (delta firstFour)
      (sideTree firstFour 4 5 (s z) (t z))) (firstFactor n w m *
        (2*(T₀+J₀) + 2*(T₁+J₁) + squareOffset n*(χ.real univ + P))) := by
  have hb := base_cost D (by omega) hρ.1 hT hJ
  have hk := pair_cost D (by omega) hρ.1 hV hK
  have h₁ := ((mass_majorant χ).add hP).scale (show 0 ≤ squareOffset n from sq_nonneg _)
  exact (((hb.add hk).add h₁).scale (firstFactor_nonneg hw m)).mono (.of_forall fun z =>
    weighted_square D firstFour hn hN hρ clock firstFour_inj (by decide : (4:Fin 6) ≠ 5)
      (s z) (t z) (six_names ..) hw he m)

end
end SKSharp.Heat.Sites
