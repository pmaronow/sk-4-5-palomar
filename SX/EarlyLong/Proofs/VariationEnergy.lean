module
public import SX.EarlyLong.Statements.Variation
public import HeatCubicSide
public import HeatCubicNativeArm
public import HeatCubicEnergy
public import HeatCubicFork
public import HeatCubicTemplateMove
public import HeatTwoChange

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper QuantitativePaper
open scoped Classical ENNReal BigOperators
open SKSharp.Heat SKSharp.Heat.Cubic SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Heat.CompactShape
open SKSharp.Heat.CompactTree SKSharp.Thermal FourPapersCommon

private instance physicalLaw_prob_private (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem abs_weighted_cross_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (W f g : Ω → ℝ) (hW : ∀ ω, 0 ≤ W ω) (hWm : MemLp W ⊤ P)
    (hf : MemLp f ⊤ P) (hg : MemLp g ⊤ P) :
    |∫ ω, W ω * (f ω * g ω) ∂P| ≤ (∫ ω, W ω * f ω ^ 2 ∂P + ∫ ω, W ω * g ω ^ 2 ∂P) / 2 := by
  have h1 : Integrable (fun ω => W ω * f ω ^ 2) P := by
    simpa only [pow_two] using (hWm.fun_mul (r := ⊤) (hf.fun_mul (r := ⊤) hf)).integrable le_top
  have h2 : Integrable (fun ω => W ω * g ω ^ 2) P := by
    simpa only [pow_two] using (hWm.fun_mul (r := ⊤) (hg.fun_mul (r := ⊤) hg)).integrable le_top
  have hpt : ∀ ω, ‖W ω * (f ω * g ω)‖ ≤ (W ω * f ω ^ 2 + W ω * g ω ^ 2) / 2 := by
    intro ω
    have habs : |f ω * g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (f ω + g ω)], by nlinarith [sq_nonneg (f ω - g ω)]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW ω)]
    have hm := mul_le_mul_of_nonneg_left habs (hW ω)
    calc W ω * |f ω * g ω| ≤ W ω * ((f ω ^ 2 + g ω ^ 2) / 2) := hm
      _ = (W ω * f ω ^ 2 + W ω * g ω ^ 2) / 2 := by ring
  have hint : Integrable (fun ω => (W ω * f ω ^ 2 + W ω * g ω ^ 2) / 2) P :=
    (h1.add h2).div_const 2
  have hb := norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
  rw [integral_div, integral_add h1 h2, Real.norm_eq_abs] at hb
  exact hb

private theorem arm_increment {X : Type} {k : ℕ} (D : Trial) (S : Spine X)
    (T : Fin k → CompactTree X) (r : Fin k) (ζ : SideOutcome D.N S)
    (G : ForkChild D (T r) → ℝ) {p p' : Level}
    (hS : S.ordered 0) (hp : S.cut 0 ≤ p) (hpp : p ≤ p')
    (hc : clockOrdered p (shapeOf (T r)).1 (shapeOf (T r)).2)
    (hc' : clockOrdered p' (shapeOf (T r)).1 (shapeOf (T r)).2) :
    ∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T r) G ω - compactArm D p (T r) G ω) ^ 2
        ∂physicalLaw D =
      (∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T r) G ω) ^ 2 ∂physicalLaw D) -
        ∫ ω, trialSideMass D S ζ ω * (compactArm D p (T r) G ω) ^ 2 ∂physicalLaw D := by
  have hm : brownianPast D p ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) :=
    vectorSpinPast_le _ _
  have hW : StronglyMeasurable[brownianPast D p] (trialSideMass D S ζ) := by
    simpa only [mul_one] using (sideWeighted_memLp D S ζ p 0 hS hp 1).1
  have hWb : MemLp (trialSideMass D S ζ) ⊤ (physicalLaw D) := by
    simpa only [mul_one] using (sideWeighted_memLp D S ζ p 0 hS hp 1).2
  have hGm : StronglyMeasurable[brownianPast D p] (compactArm D p (T r) G) :=
    (armProjection_adapted D p (shapeOf (T r)).1 (shapeOf (T r)).2 G).stronglyMeasurable
  exact weighted_increment_energy hm
    (armProjection_memLp D p' (shapeOf (T r)).1 (shapeOf (T r)).2 G)
    (armProjection_memLp D p (shapeOf (T r)).1 (shapeOf (T r)).2 G)
    hW hWb hGm (armProjection_condExp_between D hpp _ _ hc hc' G)

private theorem side_cross_le {I X : Type} {k : ℕ} (D : Trial)
    (F : I → Configuration D.N → Configuration D.N → ℝ)
    (S : Spine X) (T : Fin k → CompactTree X) (a b : I → X) (i j : I) (r s : Fin k)
    {p p' : Level} (hS : S.ordered 0) (hp : S.cut 0 ≤ p) (hpp : p ≤ p')
    (hr : clockOrdered p (shapeOf (T r)).1 (shapeOf (T r)).2)
    (hr' : clockOrdered p' (shapeOf (T r)).1 (shapeOf (T r)).2)
    (hs : clockOrdered p (shapeOf (T s)).1 (shapeOf (T s)).2)
    (hs' : clockOrdered p' (shapeOf (T s)).1 (shapeOf (T s)).2)
    (ζ : SideOutcome D.N S) :
    |∫ ω, trialSideMass D S ζ ω *
        (armDelta D S T r (a i) (b i) (F i) ζ p p' ω * armDelta D S T s (a j) (b j) (F j) ζ p p' ω)
        ∂physicalLaw D| ≤
      ((∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
            ∂physicalLaw D) -
        (∫ ω, trialSideMass D S ζ ω * (compactArm D p (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
            ∂physicalLaw D) +
        ((∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
            ∂physicalLaw D) -
          (∫ ω, trialSideMass D S ζ ω * (compactArm D p (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
            ∂physicalLaw D))) / 2 := by
  have hWnn : ∀ ω, 0 ≤ trialSideMass D S ζ ω := fun ω => trialSideMass_nonneg D S ζ ω
  have hWb : MemLp (trialSideMass D S ζ) ⊤ (physicalLaw D) := by
    simpa only [mul_one] using (sideWeighted_memLp D S ζ p 0 hS hp 1).2
  have hfm : MemLp (fun ω => armDelta D S T r (a i) (b i) (F i) ζ p p' ω) ⊤ (physicalLaw D) := by
    have h1 := armProjection_memLp D p' (shapeOf (T r)).1 (shapeOf (T r)).2
      (armPair D S T r (a i) (b i) (F i) ζ)
    have h2 := armProjection_memLp D p (shapeOf (T r)).1 (shapeOf (T r)).2
      (armPair D S T r (a i) (b i) (F i) ζ)
    exact h1.sub h2
  have hgm : MemLp (fun ω => armDelta D S T s (a j) (b j) (F j) ζ p p' ω) ⊤ (physicalLaw D) := by
    have h1 := armProjection_memLp D p' (shapeOf (T s)).1 (shapeOf (T s)).2
      (armPair D S T s (a j) (b j) (F j) ζ)
    have h2 := armProjection_memLp D p (shapeOf (T s)).1 (shapeOf (T s)).2
      (armPair D S T s (a j) (b j) (F j) ζ)
    exact h1.sub h2
  have key : |∫ ω, trialSideMass D S ζ ω *
        (armDelta D S T r (a i) (b i) (F i) ζ p p' ω * armDelta D S T s (a j) (b j) (F j) ζ p p' ω)
        ∂physicalLaw D| ≤
      ((∫ ω, trialSideMass D S ζ ω * (armDelta D S T r (a i) (b i) (F i) ζ p p' ω) ^ 2
            ∂physicalLaw D) +
        (∫ ω, trialSideMass D S ζ ω * (armDelta D S T s (a j) (b j) (F j) ζ p p' ω) ^ 2
            ∂physicalLaw D)) / 2 :=
    abs_weighted_cross_le (physicalLaw D) (trialSideMass D S ζ)
      (fun ω => armDelta D S T r (a i) (b i) (F i) ζ p p' ω)
      (fun ω => armDelta D S T s (a j) (b j) (F j) ζ p p' ω) hWnn hWb hfm hgm
  have e1 : ∫ ω, trialSideMass D S ζ ω * (armDelta D S T r (a i) (b i) (F i) ζ p p' ω) ^ 2
        ∂physicalLaw D =
      (∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
            ∂physicalLaw D) -
        (∫ ω, trialSideMass D S ζ ω * (compactArm D p (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
            ∂physicalLaw D) :=
    arm_increment D S T r ζ (armPair D S T r (a i) (b i) (F i) ζ) hS hp hpp hr hr'
  have e2 : ∫ ω, trialSideMass D S ζ ω * (armDelta D S T s (a j) (b j) (F j) ζ p p' ω) ^ 2
        ∂physicalLaw D =
      (∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
            ∂physicalLaw D) -
        (∫ ω, trialSideMass D S ζ ω * (compactArm D p (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
            ∂physicalLaw D) :=
    arm_increment D S T s ζ (armPair D S T s (a j) (b j) (F j) ζ) hS hp hpp hs hs'
  rw [e1, e2] at key
  exact key

private theorem twoValue_bound {I X : Type} {k : ℕ} (D : Trial)
    (F : I → Configuration D.N → Configuration D.N → ℝ)
    (S : Spine X) (T : Fin k → CompactTree X) (a b : I → X) (i j : I) (r s : Fin k)
    {p p' : Level} (hS : S.ordered 0) (hp : S.cut 0 ≤ p) (hpp : p ≤ p')
    (hc : ∀ t, clockOrdered p (shapeOf (T t)).1 (shapeOf (T t)).2)
    (hc' : ∀ t, clockOrdered p' (shapeOf (T t)).1 (shapeOf (T t)).2) :
    |twoValue D F (fun _ => 1) S T a b i j r s p p'| ≤
      ((∑ ζ : SideOutcome D.N S,
            ∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
              ∂physicalLaw D) -
        (∑ ζ : SideOutcome D.N S,
            ∫ ω, trialSideMass D S ζ ω * (compactArm D p (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
              ∂physicalLaw D) +
        ((∑ ζ : SideOutcome D.N S,
            ∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
              ∂physicalLaw D) -
          (∑ ζ : SideOutcome D.N S,
            ∫ ω, trialSideMass D S ζ ω * (compactArm D p (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
              ∂physicalLaw D))) / 2 := by
  have hT : twoValue D F (fun _ => 1) S T a b i j r s p p' =
      ∑ ζ : SideOutcome D.N S, ∫ ω, trialSideMass D S ζ ω *
        (armDelta D S T r (a i) (b i) (F i) ζ p p' ω * armDelta D S T s (a j) (b j) (F j) ζ p p' ω)
        ∂physicalLaw D := by
    unfold twoValue
    simp only [mul_one]
  rw [hT]
  calc |∑ ζ : SideOutcome D.N S, ∫ ω, trialSideMass D S ζ ω *
        (armDelta D S T r (a i) (b i) (F i) ζ p p' ω * armDelta D S T s (a j) (b j) (F j) ζ p p' ω)
        ∂physicalLaw D|
      ≤ ∑ ζ : SideOutcome D.N S, |∫ ω, trialSideMass D S ζ ω *
        (armDelta D S T r (a i) (b i) (F i) ζ p p' ω * armDelta D S T s (a j) (b j) (F j) ζ p p' ω)
        ∂physicalLaw D| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ζ : SideOutcome D.N S,
        (((∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
              ∂physicalLaw D) -
          (∫ ω, trialSideMass D S ζ ω * (compactArm D p (T r) (armPair D S T r (a i) (b i) (F i) ζ)) ω ^ 2
              ∂physicalLaw D)) +
        ((∫ ω, trialSideMass D S ζ ω * (compactArm D p' (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
              ∂physicalLaw D) -
          (∫ ω, trialSideMass D S ζ ω * (compactArm D p (T s) (armPair D S T s (a j) (b j) (F j) ζ)) ω ^ 2
              ∂physicalLaw D))) / 2 :=
        Finset.sum_le_sum fun ζ _ =>
          side_cross_le D F S T a b i j r s hS hp hpp (hc r) (hc' r) (hc s) (hc' s) ζ
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib]

private theorem cell_order {r : SKSharp.EL.VRoute} {σ}
    (f : SKSharp.EL.VCut r σ) {x : Level} (hx : x ∈ r.cell σ) :
    f.stem.ordered 0 ∧ f.stem.cut 0 ≤ x ∧
      ∀ t, clockOrdered x (shapeOf (f.child t)).1 (shapeOf (f.child t)).2 := by
  have hs : StrictAt 0 (r.tree σ x) := (show x ∈ physicalInterior ∧ StrictAt 0 (r.tree σ x) from hx).2
  have ho : (r.tree σ x).orderedForks := hs.2
  rw [f.plug x hx] at ho
  exact physical_frame_order f.stem x f.child ho

public theorem VariationEnergy : SKSharp.EL.VariationEnergyStatement := by
  intro s r _ σ f a b _ x hx y hy hxy
  obtain ⟨hS, hx0, hxc⟩ := cell_order f hx
  obtain ⟨_, _, hyc⟩ := cell_order f hy
  have key := twoValue_bound s.D (SKSharp.EL.VCut.payoff (r := r) (σ := σ) s) f.stem f.child
    markLeft markRight r.i r.j a b hS hx0 hxy hxc hyc
  unfold SKSharp.EL.VCut.cross SKSharp.EL.VCut.energy SKSharp.EL.VCut.square
  linarith [key]

end SKSharp.EarlyLong.Proofs
