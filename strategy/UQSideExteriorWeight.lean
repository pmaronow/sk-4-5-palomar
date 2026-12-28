module
public import UQSideDeparture

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat CompactShape CompactTree Spine Cubic
open scoped Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Type}

private instance (D : Trial) (S : Spine X) :
    MeasurableSingletonClass (SideOutcome D.N S) := forestOutcomeSingleton S.sideShape

def exteriorFiber (D : Trial) (S : Spine X) (x : X) (σ : Configuration D.N) :
    Finset (SideOutcome D.N S) :=
  Finset.univ.filter (fun ζ => sideSpin D S ζ x = σ)

def exteriorFiberMass (D : Trial) (S : Spine X) (x : X) (σ : Configuration D.N)
    (ω : Path.Point D) : ℝ :=
  ∑ ζ ∈ exteriorFiber D S x σ, trialSideMass D S ζ ω

def exteriorFiberPayoff (D : Trial) (S : Spine X) (x : X) (σ : Configuration D.N)
    (G : SideOutcome D.N S → ℝ) (ω : Path.Point D) : ℝ :=
  ∑ ζ ∈ exteriorFiber D S x σ, trialSideMass D S ζ ω * G ζ

def sideExteriorWeight (D : Trial) (S : Spine X) (x : X) (G : SideOutcome D.N S → ℝ)
    (y : Path.Branch D) : ℝ :=
  exteriorFiberPayoff D S x y.2 G y.1 / exteriorFiberMass D S x y.2 y.1

private theorem exteriorFiberMass_nonneg (D : Trial) (S : Spine X) (x : X) (σ : Configuration D.N)
    (ω : Path.Point D) : 0 ≤ exteriorFiberMass D S x σ ω :=
  Finset.sum_nonneg (fun ζ _ => trialSideMass_nonneg D S ζ ω)

private theorem exteriorFiberPayoff_abs_le (D : Trial) (S : Spine X) (x : X)
    (G : SideOutcome D.N S → ℝ) {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C)
    (σ : Configuration D.N) (ω : Path.Point D) :
    |exteriorFiberPayoff D S x σ G ω| ≤ exteriorFiberMass D S x σ ω*C := by
  unfold exteriorFiberPayoff exteriorFiberMass
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ζ _ => ?_)
  rw [abs_mul,abs_of_nonneg (trialSideMass_nonneg D S ζ ω)]
  exact mul_le_mul_of_nonneg_left (hC ζ) (trialSideMass_nonneg D S ζ ω)

theorem sideExteriorWeight_abs_le (D : Trial) (S : Spine X) (x : X)
    (G : SideOutcome D.N S → ℝ) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ ζ, |G ζ| ≤ C)
    (y : Path.Branch D) : |sideExteriorWeight D S x G y| ≤ C := by
  unfold sideExteriorWeight
  rcases eq_or_lt_of_le (exteriorFiberMass_nonneg D S x y.2 y.1) with h | h
  · simpa only [← h,div_zero,abs_zero] using hC₀
  · rw [abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm C]
    exact exteriorFiberPayoff_abs_le D S x G hC y.2 y.1

theorem sideExteriorWeight_adapted (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) {a q : Level} (hS : S.ordered a) (hq : S.cut a ≤ q)
    (x : X) (G : SideOutcome D.N S → ℝ) (σ : Configuration D.N) :
    Measurable[Path.past D q] (fun ω => sideExteriorWeight D S x G (ω,σ)) := by
  let _ : MeasurableSpace (Path.Point D) := Path.past D q
  have hM (ζ : SideOutcome D.N S) : Measurable (fun ω : Path.Point D => trialSideMass D S ζ ω) :=
    (trialSideMass_adapted D q S a hS hq ζ).mono (Energy.rawPast_le D hN hρ q) le_rfl
  unfold sideExteriorWeight exteriorFiberPayoff exteriorFiberMass
  exact (Finset.measurable_sum (exteriorFiber D S x σ) (fun ζ _ => (hM ζ).mul_const (G ζ))).div
    (Finset.measurable_sum (exteriorFiber D S x σ) fun ζ _ => hM ζ)

theorem sideExteriorWeight_measurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (S : Spine X) {a q : Level} (hS : S.ordered a) (hq : S.cut a ≤ q)
    (x : X) (G : SideOutcome D.N S → ℝ) :
    Measurable (sideExteriorWeight D S x G) := by
  have hM (σ : Configuration D.N) : Measurable (fun ω => sideExteriorWeight D S x G (ω,σ)) :=
    (sideExteriorWeight_adapted D hN hρ S hS hq x G σ).mono (Path.pastLe hN hρ q) le_rfl
  have he (y : Path.Branch D) : sideExteriorWeight D S x G y =
      ∑ σ : Configuration D.N, if y.2 = σ then sideExteriorWeight D S x G (y.1,σ) else 0 := by
    rcases y with ⟨ω,σ⟩
    exact (Finset.sum_ite_eq_of_mem _ σ (fun τ => sideExteriorWeight D S x G (ω,τ))
      (Finset.mem_univ σ)).symm
  rw [funext he]
  exact Finset.measurable_sum _ fun σ _ =>
    Measurable.ite (measurable_snd (measurableSet_singleton σ)) ((hM σ).comp measurable_fst) measurable_const

private theorem exteriorFiberMass_eq (D : Trial) (S : Spine X)
    (x : X) (σ : Configuration D.N) (ω : Path.Point D) :
    exteriorFiberMass D S x σ ω =
      ((S.trialSideKernel D ω).map (fun ζ => sideSpin D S ζ x)).real {σ} := by
  let _ := S.trialSideKernel_markov D
  let K := S.trialSideKernel D ω
  let f : SideOutcome D.N S → Configuration D.N := fun ζ => sideSpin D S ζ x
  let E := f ⁻¹' {σ}
  have hf : Measurable f := measurable_of_finite _
  have hE : MeasurableSet E := hf (measurableSet_singleton _)
  change _ = (K.map f).real {σ}
  rw [measureReal_def,Measure.map_apply hf (measurableSet_singleton _)]
  change _ = K.real E
  have he : (∫ ζ, E.indicator (fun _ => (1:ℝ)) ζ ∂K) = K.real E := integral_indicator_one hE
  rw [← he,integral_fintype Integrable.of_finite]
  unfold exteriorFiberMass exteriorFiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ζ _
  by_cases hζ : sideSpin D S ζ x = σ
  · simp [hζ,E,f,trialSideMass,K]
  · simp [hζ,E,f,K]

private theorem exteriorFiberMass_mul_weight (D : Trial) (S : Spine X) (x : X)
    (G : SideOutcome D.N S → ℝ) {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C)
    (σ : Configuration D.N) (ω : Path.Point D) :
    exteriorFiberMass D S x σ ω*sideExteriorWeight D S x G (ω,σ) =
      exteriorFiberPayoff D S x σ G ω := by
  unfold sideExteriorWeight
  rcases eq_or_lt_of_le (exteriorFiberMass_nonneg D S x σ ω) with h | h
  · have hb := exteriorFiberPayoff_abs_le D S x G hC σ ω
    rw [← h,zero_mul] at hb
    rw [← h,zero_mul]
    exact (abs_nonpos_iff.mp hb).symm
  · field_simp [h.ne']

theorem sideExteriorWeight_read_eq (D : Trial) (hρ : 0 < D.ρ)
    (S : Spine X) (hS : S.sideOrdered) (a : Level) (x : X) (hx : S.labels.count x = 1)
    (G : SideOutcome D.N S → ℝ) {C : ℝ} (hC : ∀ ζ, |G ζ| ≤ C) (q p : Level) :
    ∀ᵐ ω ∂Path.law D,
      (∑ ζ, trialSideMass D S ζ ω*G ζ*terminalIncrement D q p (ω,sideSpin D S ζ x)) =
        averagedExteriorIncrement D (exteriorDeparture a S x) q p (sideExteriorWeight D S x G) ω := by
  filter_upwards [trialSideKernel_map_exterior D hρ S hS a x hx] with ω hm
  have hMass (σ : Configuration D.N) : Path.weight D (exteriorDeparture a S x) σ ω =
      exteriorFiberMass D S x σ ω := by
    rw [exteriorFiberMass_eq,hm,Path.weight]
  rw [averagedExteriorIncrement,Path.read_sum]
  simp only [hMass,← mul_assoc,exteriorFiberMass_mul_weight D S x G hC]
  simp only [exteriorFiberPayoff,Finset.sum_mul]
  exact (Finset.sum_fiberwise Finset.univ (fun ζ => sideSpin D S ζ x)
    (fun ζ => trialSideMass D S ζ ω*G ζ*terminalIncrement D q p (ω,sideSpin D S ζ x))).symm.trans
    (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ζ hζ => by
      have he : sideSpin D S ζ x = σ := (Finset.mem_filter.mp hζ).2
      rw [he])

end
end SKSharp.UpperFlank
