module
public import SX.Lower.Statements.Mixed
import EnergyThermalWeight
import EnergyDrawThermalLaw
import ShortMixedDoublePath
import HeatFarDirectCost
import EnergyThermalWordPrice
import SidesGrowth
import MovingPrice
import PlacementComb

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper

private theorem sideAvg_nonneg {D : Trial} {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (hG : ∀ w, 0 ≤ G w) (ω : Path.Point D) : 0 ≤ jointSideAverage D x G ω := by
  unfold jointSideAverage
  exact integral_nonneg fun y => hG _

private theorem sideAvg_memLp {D : Trial} {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    {C : ℝ} (hG : ∀ w, ‖G w‖ ≤ C) :
    MemLp (fun ω : Path.Point D => jointSideAverage D x G ω) ⊤ (Path.law D) :=
  Heat.Sites.rawPrefixRead_memLp_top D (Heat.Placement.comb (jointPast x.1)) G hG

private theorem sideAvg_zero {D : Trial} {j : ℕ} (x : JointTimes j) (T : JointTest j D.N)
    (ω : Path.Point D) : jointSideAverage D x (fun w => |T w| ^ 0) ω = 1 := by
  have hK := (Heat.Placement.comb (jointPast x.1)).trialSideKernel_markov D
  have hP := hK.isProbabilityMeasure ω
  unfold jointSideAverage
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
  exact probReal_univ

private theorem sq_bound {t M : ℝ} (h : |t| ≤ M) (k : ℕ) : ‖|t| ^ k‖ ≤ M ^ k := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) k)]
  exact pow_le_pow_left₀ (abs_nonneg t) h k

private theorem weighted_price (χ : Measure ℝ) {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p : ℝ → Level} {W : ℝ → Path.Point D → ℝ} {E : ℝ}
    (hW : ∀ z, MemLp (W z) ⊤ (Path.law D)) (hnn : ∀ z ω, 0 ≤ W z ω)
    (hT : Energy.WordThermalPrice D χ p W E) :
    Moving.Majorant χ (fun z => ∫ ω, W z ω * Energy.drawThermal D (p z) ω ∂Path.law D) (3 * E) := by
  have hV : Moving.Majorant χ (fun z => ∫ ω, W z ω * Energy.V D (p z) ω ∂Path.law D) E := by
    have e : (fun z => ∫ ω, |W z ω| * Energy.V D (p z) ω ∂Path.law D) =
        fun z => ∫ ω, W z ω * Energy.V D (p z) ω ∂Path.law D := by
      funext z
      congr 1
      funext ω
      rw [abs_of_nonneg (hnn z ω)]
    rw [← e]
    exact hT.transverse
  have hJ : Moving.Majorant χ
      (fun z => ∫ ω, W z ω * Path.covarianceForm D (p z) (Path.x D (p z) ω) ω ∂Path.law D) E := by
    have e : (fun z => ∫ ω, |W z ω| * Path.covarianceForm D (p z) (Path.x D (p z) ω) ω ∂Path.law D) =
        fun z => ∫ ω, W z ω * Path.covarianceForm D (p z) (Path.x D (p z) ω) ω ∂Path.law D := by
      funext z
      congr 1
      funext ω
      rw [abs_of_nonneg (hnn z ω)]
    rw [← e]
    exact hT.longitudinal
  have h := Energy.weightedDrawThermal_majorant (χ := χ) D hN hρ p W
    (Filter.Eventually.of_forall fun z => hW z) hV hJ
  rw [show E + 2 * E = 3 * E by ring] at h
  exact h

private theorem unary_price (χ : Measure ℝ) {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p : ℝ → Level} {E : ℝ} (hT : Energy.WordThermalPrice D χ p (fun _ _ => (1:ℝ)) E) :
    Moving.Majorant χ (fun z => physicalThermalSquare D (p z)) (3 * E) := by
  have hW : ∀ z : ℝ, MemLp (fun _ : Path.Point D => (1:ℝ)) ⊤ (Path.law D) := fun _ =>
    MemLp.of_bound aestronglyMeasurable_const 1 (Filter.Eventually.of_forall fun _ => by simp)
  have h := weighted_price χ hN hρ (W := fun _ _ => (1:ℝ)) hW (fun _ _ => zero_le_one) hT
  have h2 : Moving.Majorant χ (fun z => ∫ ω, (1:ℝ) * Energy.drawThermal D (p z) ω ∂Path.law D) (3 * E) := h
  have e : (fun z => ∫ ω, (1:ℝ) * Energy.drawThermal D (p z) ω ∂Path.law D) =
      fun z => physicalThermalSquare D (p z) := by
    funext z
    simp only [one_mul]
    exact Energy.drawThermal_integral_eq D (p z)
  rw [e] at h2
  exact h2

private theorem unary_price' (χ : Measure ℝ) {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {p : ℝ → Level} {H : ℝ → Path.Point D → ℝ} {E : ℝ} (hH : ∀ z ω, H z ω = 1)
    (hT : Energy.WordThermalPrice D χ p H E) :
    Moving.Majorant χ (fun z => physicalThermalSquare D (p z)) (3 * E) := by
  have e : H = fun _ _ => (1:ℝ) := funext fun z => funext fun ω => hH z ω
  rw [e] at hT
  exact unary_price χ hN hρ hT

private theorem nat_bound_pow (m : ℕ) : 9 * m ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

private theorem nat_key (d L : ℕ) (hL : L ≤ d + 1) : 6 + 3 * L ≤ 2 ^ (4 * (d + 1) ^ 2) := by
  have h1 := nat_bound_pow (d + 1)
  have h2 : (16:ℕ) ^ (d + 1) = 2 ^ (4 * (d + 1)) := by
    rw [pow_mul]
    norm_num
  have h3 : 2 ^ (4 * (d + 1)) ≤ 2 ^ (4 * (d + 1) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by norm_num) (d + 1)))
  calc 6 + 3 * L ≤ 9 * (d + 1) := by omega
    _ ≤ 16 ^ (d + 1) := h1
    _ = 2 ^ (4 * (d + 1)) := h2
    _ ≤ 2 ^ (4 * (d + 1) ^ 2) := h3

private theorem price_key (d L h : ℕ) (hL : L ≤ d + 1) :
    (6 + 3 * (L:ℝ)) * SKSharp.Sides.price d h ≤ SKSharp.Sides.price d (h + 4) := by
  have hr : (6 + 3 * (L:ℝ)) ≤ (2:ℝ) ^ (4 * (d + 1) ^ 2) := by
    exact_mod_cast nat_key d L hL
  unfold SKSharp.Sides.price
  rw [show (h + 4) * (d + 1) ^ 2 = h * (d + 1) ^ 2 + 4 * (d + 1) ^ 2 by ring, pow_add]
  have hp : (0:ℝ) ≤ (2:ℝ) ^ (h * (d + 1) ^ 2) := by positivity
  calc (6 + 3 * (L:ℝ)) * (2:ℝ) ^ (h * (d + 1) ^ 2)
      ≤ (2:ℝ) ^ (4 * (d + 1) ^ 2) * (2:ℝ) ^ (h * (d + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hr hp
    _ = (2:ℝ) ^ (h * (d + 1) ^ 2) * (2:ℝ) ^ (4 * (d + 1) ^ 2) := mul_comm _ _

public theorem MixedLocal : SKSharp.Low.MixedLocalStatement := by
  intro h
  refine ⟨h + 4, ?_⟩
  intro P X hCh hTh
  unfold SKSharp.Low.Sample.MixLocal
  intro s hs e
  have hd : SKSharp.Low.depth s ≤ X.d := by
    unfold SKSharp.Low.depth
    omega
  have hN : 2 ≤ X.D.N := by
    rw [X.hN]
    exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hr : 0 ≤ X.r := by
    unfold SKSharp.Low.Sample.r SKSharp.radius
    positivity
  obtain ⟨hstI, hstE⟩ := hCh.stages s hd
  obtain ⟨M, hM⟩ := hCh.bounded s

  have hW2 : ∀ z, MemLp (fun ω => X.sidePower s e 2 z ω) ⊤ (Path.law X.D) := fun z =>
    sideAvg_memLp (X.times s e z) (fun w => |X.test s z w| ^ 2)
      (fun w => sq_bound (hM z w) 2)
  have hnn2 : ∀ z ω, 0 ≤ X.sidePower s e 2 z ω := fun z ω =>
    sideAvg_nonneg (X.times s e z) (fun w => |X.test s z w| ^ 2)
      (fun w => pow_nonneg (abs_nonneg _) _) ω
  have T2 := hTh s hd e (SKSharp.Low.depth s) hd (X.offset s e) (X.width s) (hstE e) le_rfl 2
    (by norm_num)
  have T1 : Moving.Majorant X.χ
      (fun z => ∫ ω, X.sidePower s e 2 z ω * Energy.drawThermal X.D (X.mark s e z) ω ∂Path.law X.D)
      (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3)) :=
    weighted_price X.χ hN hρ (p := SKSharp.LowerFork.translatedMark (X.offset s e))
      (W := fun z ω => X.sidePower s e 2 z ω) hW2 hnn2 T2

  have T0 := hTh s hd e (SKSharp.Low.depth s) hd (X.offset s e) (X.width s) (hstE e) le_rfl 0
    (Nat.zero_le _)
  have T3 : Moving.Majorant X.χ
      (fun z => physicalThermalSquare X.D (X.mark s e z))
      (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3)) :=
    unary_price' X.χ hN hρ (H := fun z ω => X.sidePower s e 0 z ω)
      (fun z ω => sideAvg_zero (X.times s e z) (X.test s z) ω) T0

  have Tp : ∀ i : Fin s.length, Moving.Majorant X.χ
      (fun z => physicalThermalSquare X.D (X.past s z i))
      (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3)) := fun i =>
    unary_price' X.χ hN hρ (H := fun z ω => X.sidePower s e 0 z ω)
      (fun z ω => sideAvg_zero (X.times s e z) (X.test s z) ω)
      (hTh s hd e (SKSharp.Low.depth s) hd (X.offsets s i) (X.widths s i) (hstI i) le_rfl 0
        (Nat.zero_le _))
  have T4 := Moving.Majorant.finsetPrice (Finset.univ : Finset (Fin s.length))
    (fun i z => physicalThermalSquare X.D (X.past s z i)) (C := 3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3))
    (fun i _ => Tp i)
  rw [Finset.card_univ, Fintype.card_fin] at T4
  have hL : s.length ≤ SKSharp.Low.depth s + 1 := by
    unfold SKSharp.Low.depth
    omega
  have key := price_key (SKSharp.Low.depth s) s.length h hL
  have hnum : (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3)
      + 3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3))
      + (s.length:ℝ) * (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3))
      ≤ SKSharp.Sides.price (SKSharp.Low.depth s) (h + 4) * X.r ^ 3 := by
    have e1 : (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3)
        + 3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3))
        + (s.length:ℝ) * (3 * (SKSharp.Sides.price (SKSharp.Low.depth s) h * X.r ^ 3))
        = ((6 + 3 * (s.length:ℝ)) * SKSharp.Sides.price (SKSharp.Low.depth s) h) * X.r ^ 3 := by
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right key (pow_nonneg hr 3)
  have T5 := ((T1.add T3).add T4).enlarge hnum
  refine T5.mono (Filter.Eventually.of_forall fun y => le_of_eq rfl)

end SKSharp.Lower.Proofs
