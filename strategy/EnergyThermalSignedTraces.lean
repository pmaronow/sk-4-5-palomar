module
public import SidesSigned
public import EnergyThermalSideInput
public import EnergyThermalMarkLift

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Path SKSharp.LowerFork SKSharp.Heat.Sites SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem signedStageTrace_eventually {β η : ℝ} (hβ : 1 < β) (J : Core β) (hη : 0 < η) (J₀ : ℕ) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
      ∀ {D : Trial} {ι : ℕ} {l : Fin ι → ℝ} {B M L δ R : ℝ},
        Design D J l B M L δ R → ∀ {s : Fin ι → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ s →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        ∀ d j : ℕ, 2 ≤ j → 2*j ≤ J₀*(d+1) →
        (∀ i<d, radius n^10 < 1/(2:ℝ)^(i^3)) →
        ∀ {χ : Measure ℝ} [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ x ∂χ, x ∈ retainedRegion D J l L (radius n) η) →
        ∀ {u w a W : ℝ}, Sides.Stage (radius n) d u w → Sides.Stage (radius n) d a W →
        let p := translatedMark u
        let t := translatedMark a
        let F := fun x => (Path.law D)[Path.sidePair D (t x) W (2*j)|Path.past D (min (p x) (t x))]
        let ρ := Sides.price d P*radius n^3
        Majorant χ (fun x => ∫ ω, pairProjection D (p x) (t x) W j ω*V D (p x) ω ∂Path.law D) ρ ∧
        Majorant χ (fun x => ∫ ω, F x ω*V D (p x) ω ∂Path.law D) ρ ∧
        Majorant χ (fun x => ∫ ω, F x ω*V D (min (p x) (t x)) ω ∂Path.law D) (2*ρ) := by
  obtain ⟨P,h⟩ := Sides.signed_trace hβ J hη J₀ 0
  refine ⟨P,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn hn₀
  intro b hb D ι l B M L δ R dsg s hf hN hρ hFloor d j hj hj₀ hDepth χ _ hχ hSupp u w a W hp hq
  dsimp only
  let p := translatedMark u
  let t := translatedMark a
  let F := fun x => (Path.law D)[Path.sidePair D (t x) W (2*j)|Path.past D (min (p x) (t x))]
  let G := fun x => (Path.law D)[Path.sidePair D (t x) W j|Path.past D (min (p x) (t x))]
  let Z := Sides.price d P*radius n^3
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn₀
  have hr : 0 < radius n := radius_pos (by omega)
  have ht : 0 < D.ρ := hρ.symm ▸ sq_pos_of_pos hr
  have hFn : ∀ᵐ x ∂χ, 0 ≤ᵐ[Path.law D] F x :=
    .of_forall fun x => condExp_nonneg (.of_forall (Path.sidePair_nonneg D (t x) W (2*j)))
  have hGn : ∀ᵐ x ∂χ, 0 ≤ᵐ[Path.law D] G x :=
    .of_forall fun x => condExp_nonneg (.of_forall (Path.sidePair_nonneg D (t x) W j))
  have hsquare : ∀ᵐ x ∂χ, ∀ᵐ ω ∂Path.law D, (G x ω)^2 ≤ F x ω :=
    .of_forall fun x => projectedSidePair_sq_le D (t x) (min (p x) (t x)) W j
  have hDomG : ∀ᵐ x ∂χ, ∀ᵐ ω ∂Path.law D, G x ω ≤ 1+F x ω := by
    filter_upwards [hsquare] with x hx
    filter_upwards [hx] with ω hω
    linarith only [hω,sq_nonneg (G x ω-1/2)]
  have hDomF : ∀ᵐ x ∂χ, ∀ᵐ ω ∂Path.law D, F x ω ≤ 1+F x ω :=
    .of_forall fun _ => .of_forall fun _ => le_add_of_nonneg_left zero_le_one
  let m := (Finset.univ : Finset Unit)
  let a' := fun _ : Unit => a
  let W' := fun _ : Unit => W
  let Y := fun _ : Unit => F
  have hm : m.card ≤ J₀*(d+1) := by
    change 1 ≤ J₀*(d+1)
    omega
  have ha : ∀ i ∈ m, Sides.Stage (radius n) d (a' i) (W' i) := fun _ _ => hq
  have hy : ∀ i ∈ m, ∀ᵐ x ∂χ, Sides.projected D (translatedMark (a' i) x) (W' i) (2*j) (Y i x) :=
    fun _ _ => .of_forall fun x => Or.inr ⟨min (p x) (t x),.rfl⟩
  have hUnit := Sides.Small.unit d
  have hG₁ : ∀ᵐ x ∂χ, ∀ᵐ ω ∂law D, G x ω ≤ (1:ℝ)*(1+∑ i ∈ m, Y i x ω) := by
    simpa only [m,Y,Finset.univ_unique,Finset.sum_singleton,one_mul] using hDomG
  have hF₁ : ∀ᵐ x ∂χ, ∀ᵐ ω ∂law D, F x ω ≤ (1:ℝ)*(1+∑ i ∈ m, Y i x ω) := by
    simpa only [m,Y,Finset.univ_unique,Finset.sum_singleton,one_mul] using hDomF
  have hpG : Majorant χ (fun x => ∫ ω, G x ω*V D (p x) ω ∂law D) Z :=
    hn b hb dsg hf hN hρ hFloor d j hj hj₀ hDepth hχ hSupp hp hm ha hy hUnit hGn hG₁
  have hpF : Majorant χ (fun x => ∫ ω, F x ω*V D (p x) ω ∂law D) Z :=
    hn b hb dsg hf hN hρ hFloor d j hj hj₀ hDepth hχ hSupp hp hm ha hy hUnit hFn hF₁
  have hqF : Majorant χ (fun x => ∫ ω, F x ω*V D (t x) ω ∂law D) Z :=
    hn b hb dsg hf hN hρ hFloor d j hj hj₀ hDepth hχ hSupp hq hm ha hy hUnit hFn hF₁
  have hGt : Majorant χ (fun x => ∫ ω, pairProjection D (p x) (t x) W j ω*V D (p x) ω ∂law D) Z := by
    apply hpG.mono
    refine .of_forall fun x => le_of_eq (integral_congr_ae ?_)
    exact (pairProjection_eq_cut D hN₀ ht (p x) (t x) W j).mono fun ω hω =>
      congrArg (fun z : ℝ => z * V D (p x) ω) hω
  refine ⟨hGt,hpF,((hpF.add hqF).mono ?_).enlarge (le_of_eq (by ring))⟩
  refine .of_forall fun x => ?_
  change (∫ ω, F x ω*V D (min (p x) (t x)) ω ∂law D) ≤
    (∫ ω, F x ω*V D (p x) ω ∂law D)+(∫ ω, F x ω*V D (t x) ω ∂law D)
  have hNon (q : Level) : 0 ≤ ∫ ω, F x ω*V D q ω ∂law D :=
    integral_nonneg_of_ae ((condExp_nonneg (m:=past D (min (p x) (t x)))
      (.of_forall (Path.sidePair_nonneg D (t x) W (2*j)))).mono fun ω hz => mul_nonneg hz (V_nonneg D q ω))
  rcases le_total (p x) (t x) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (hNon (t x))
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (hNon (p x))

end
end SKSharp.Energy
