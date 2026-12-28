module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory

public theorem CubicIntegral : SKSharp.EL.CubicIntegralStatement := by
  intro s r F K Y hK hReg hF0 hY hae hbd
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure s.D) := by
    unfold SKUpper.freeMeasure
    infer_instance

  have hL : ∀ z, |SKSharp.EL.cubeObserved z| ≤ 1 :=
    fun z => (SKSharp.Heat.Sites.pair_abs SKSharp.EL.cubeLeft SKSharp.EL.cubeRight z).le

  have hf : SKSharp.Heat.TreeTestMeasurable (fun _ : Unit =>
      SKSharp.Heat.Sites.endpointCubicTest s.D s.time.1 s.Q id (fun _ => (1:ℝ))
        SKSharp.EL.cubeObserved r.A) :=
    SKSharp.Heat.Sites.endpointCubicTest_measurable s.D s.time.1 s.Q id measurable_id
      (fun (_ : Unit) => fun (_ : _) => (1:ℝ)) (fun _ => measurable_const)
      SKSharp.EL.cubeObserved hL r.A

  obtain ⟨C, hC, hb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ V,
      ‖SKSharp.Heat.Sites.endpointCubicTest s.D s.time.1 s.Q id (fun _ => (1:ℝ))
        SKSharp.EL.cubeObserved r.A V‖ ≤ C :=
    ⟨|SKSharp.Heat.Sites.cumulantBound r.A * (1 * 2 ^ r.A.card)|, abs_nonneg _, fun V =>
      (SKSharp.Heat.Sites.endpointCubicTest_bound s.D s.time.1 s.Q id zero_le_two zero_le_one
        (fun x hx => hx) (fun _ => (1:ℝ)) (fun _ => by norm_num) SKSharp.EL.cubeObserved hL
        r.A V).trans (le_abs_self _)⟩

  have hPreg : SKSharp.Heat.Placement.Regular (r.panel s) :=
    SKSharp.Heat.Placement.Route.regular_panel
      (SKSharp.Heat.CompactWeights.ofFree_bounded s.D.s (SKUpper.freeMeasure s.D))
      (SKSharp.Heat.CompactWeights.ofFree_left_measurable s.D.s (SKUpper.freeMeasure s.D))
      (SKSharp.Heat.CompactWeights.ofFree_right_measurable s.D.s (SKUpper.freeMeasure s.D))
      hf hC hb r.placed

  have hpt : ∀ σ, r.good σ → |r.panel s σ| ≤ K * F σ := by
    intro σ hg
    by_cases ha : r.R.allowed σ
    · exact hbd σ hg ha
    · have hz : r.panel s σ = 0 := by
        unfold SKSharp.EL.CubicRoute.panel SKSharp.Heat.Placement.Route.panel
        rw [SKSharp.Heat.Placement.Route.factor_eq, ite_eq_right ha, zero_mul]
      rw [hz, abs_zero]
      exact mul_nonneg hK (hF0 σ)

  have hGnn : ∀ σ, 0 ≤ min |r.panel s σ| (K * F σ) := fun σ =>
    le_min (abs_nonneg _) (mul_nonneg hK (hF0 σ))
  have hle : ∀ σ, min |r.panel s σ| (K * F σ) ≤ K * F σ := fun σ => min_le_right _ _
  have hae' : SKSharp.Heat.Placement.SlotsAE (SKUpper.freeMeasure s.D)
      (fun τ => |r.panel s τ| = min |r.panel s τ| (K * F τ)) r.list id :=
    SKSharp.Heat.Placement.SlotsAE.mono r.list id hae (fun τ hτ => (min_eq_left (hpt τ hτ)).symm)
  have hcongr : SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
      (fun τ => |r.panel s τ|) r.list id =
      SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
      (fun τ => min |r.panel s τ| (K * F τ)) r.list id :=
    SKSharp.Heat.Placement.SlotsAE.integrateSlots_congr r.list id hae'
  have hreg2 : SKSharp.Heat.Placement.Regular (fun σ => K * F σ) :=
    SKSharp.Heat.Placement.regular_mul (SKSharp.Heat.Placement.regular_const K) hReg
  have hmono : SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
      (fun τ => min |r.panel s τ| (K * F τ)) r.list id ≤
      SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
      (fun σ => K * F σ) r.list id :=
    SKSharp.Heat.Placement.integrateSlots_mono (SKUpper.freeMeasure s.D) r.list
      (fun τ => min |r.panel s τ| (K * F τ)) (fun σ => K * F σ) hGnn hreg2 hle id

  have hfac : SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
      (fun σ => K * F σ) r.list id =
      K * SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D) F r.list id :=
    SKSharp.Heat.Placement.integrateSlots_factor (SKUpper.freeMeasure s.D) r.list
      (fun _ => K) F (fun _ _ _ _ => rfl) id
  refine ⟨hPreg, ?_⟩
  calc |SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D) (r.panel s) r.list id|
      ≤ SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
          (fun τ => |r.panel s τ|) r.list id :=
        SKSharp.Heat.Placement.integrateSlots_abs_le hPreg r.list id
    _ = SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
          (fun τ => min |r.panel s τ| (K * F τ)) r.list id := hcongr
    _ ≤ SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D)
          (fun σ => K * F σ) r.list id := hmono
    _ = K * SKSharp.Heat.Placement.integrateSlots (SKUpper.freeMeasure s.D) F r.list id := hfac
    _ ≤ K * Y := mul_le_mul_of_nonneg_left hY hK

end SKSharp.EarlyLong.Proofs
