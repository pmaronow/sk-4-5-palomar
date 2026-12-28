module
public import SitesDetachedPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

theorem pairArmTrace_one_integral (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (t q p : Level) (w : ℝ) (j : ℕ) :
    let H := (Path.law D)[Path.sidePair D q w (2*j)|Path.past D t]
    (∫ ω, pairArmTrace D t q p w j (fun _ => 1) ω ∂Path.law D) =
      ((∫ ω, H ω*V D t ω ∂Path.law D)+(∫ ω, H ω*V D p ω ∂Path.law D))/2 := by
  let H := (Path.law D)[Path.sidePair D q w (2*j)|Path.past D t]
  have hSide : MemLp (Path.sidePair D q w (2*j)) ⊤ (Path.law D) :=
    MemLp.of_bound ((Path.sidePair_meas D w (2*j)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ((2/|w|)^(2*j))
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w (2*j) ω)]
        exact Path.sidePair_bound D q w (2*j) ω)
  have hH : MemLp H ⊤ (Path.law D) := hSide.condExp le_top
  have hi (u : Level) : Integrable (fun ω => H ω*V D u ω) (Path.law D) :=
    (hH.fun_mul (V_memLp_top D hN hρ u)).integrable le_top
  change (∫ ω, pairArmTrace D t q p w j (fun _ => 1) ω ∂Path.law D) =
    ((∫ ω, H ω*V D t ω ∂Path.law D)+(∫ ω, H ω*V D p ω ∂Path.law D))/2
  rw [← integral_add (hi t) (hi p),← integral_div]
  have e (a b h : ℝ) : ((a+b)/2)*1^2*h = (h*a+h*b)/2 := by ring
  exact integral_congr_ae (.of_forall fun ω => e (V D t ω) (V D p ω) (H ω))

theorem detachedPrice_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t q p : T → Level) (w : ℝ) (j : ℕ)
    {J₀ A B : ℝ} (hJ : Moving.Majorant χ (fun z => longitudinal D (p z)) J₀)
    (ht : Moving.Majorant χ (fun z => ∫ ω, (Path.law D)[Path.sidePair D (q z) w (2*j)|Path.past D (t z)] ω*
      V D (t z) ω ∂Path.law D) A)
    (hp : Moving.Majorant χ (fun z => ∫ ω, (Path.law D)[Path.sidePair D (q z) w (2*j)|Path.past D (t z)] ω*
      V D (p z) ω ∂Path.law D) B) :
    Moving.Majorant χ (fun z => detachedPrice D (t z) (q z) (p z) w j) (Real.sqrt J₀*Real.sqrt ((A+B)/2)) := by
  let T₀ := fun z => ∫ ω, (Path.law D)[Path.sidePair D (q z) w (2*j)|Path.past D (t z)] ω *
    V D (t z) ω ∂Path.law D
  let P₀ := fun z => ∫ ω, (Path.law D)[Path.sidePair D (q z) w (2*j)|Path.past D (t z)] ω *
    V D (p z) ω ∂Path.law D
  have hv : Moving.Majorant χ (fun z => (1/2:ℝ)*(T₀ z+P₀ z)) ((1/2:ℝ)*(A+B)) :=
    (ht.add hp).scale (show 0 ≤ (1/2:ℝ) by norm_num)
  have hV : Moving.Majorant χ (fun z => ∫ ω, pairArmTrace D (t z) (q z) (p z) w j (fun _ => 1) ω ∂Path.law D)
      ((1/2:ℝ)*(A+B)) := hv.mono (.of_forall fun z => le_of_eq (
    (pairArmTrace_one_integral D hN hρ (t z) (q z) (p z) w j).trans
      (show (T₀ z+P₀ z)/2 = (1/2:ℝ)*(T₀ z+P₀ z) by rw [div_eq_inv_mul,one_div])))
  have hc : (1/2:ℝ)*(A+B) = (A+B)/2 := by ring
  rw [hc] at hV
  exact sqrtProduct_majorant hJ hV

theorem sqrt_uniformPrice_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
    {J F : T → ℝ} {J₀ m K : ℝ} (hJ : Moving.Majorant χ J J₀) (hMass : χ.real univ ≤ m) (hK : 0 ≤ K)
    (hF : ∀ᵐ z ∂χ, F z ≤ Real.sqrt (J z)*K) :
    Moving.Majorant χ F (K*Real.sqrt J₀*Real.sqrt m) := by
  have h1 : Moving.Majorant χ (fun _ => (1:ℝ)) m := by
    refine ⟨fun _ => (1:ℝ),integrable_const _,?_,.of_forall (fun _ => ⟨zero_le_one,le_rfl⟩)⟩
    rw [integral_const,smul_eq_mul,mul_one]
    exact hMass
  have h := (sqrtProduct_majorant hJ h1).scale hK
  refine (h.mono ?_).enlarge (le_of_eq (by ring))
  filter_upwards [hF] with z hz
  simpa only [Real.sqrt_one,mul_one,mul_comm K] using hz

end
end SKSharp.Energy
