module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory QuantitativePaper
open scoped Classical

public theorem CubicPanel : SKSharp.EL.CubicPanelStatement := by
  unfold SKSharp.EL.CubicPanelStatement
  intro s v r hv σ _hg hal hsh K hK hF hF2 hH hM

  have hT0 : ∀ z, 0 ≤ SKSharp.EL.cubeThird s z := by
    intro z
    simp only [SKSharp.EL.cubeThird, SKUpper.momentPower]
    exact integral_nonneg fun x => pow_nonneg (abs_nonneg _) 3
  have hG0 : ∀ z, 0 ≤ SKSharp.EL.cubeGain s z := by
    intro z
    unfold SKSharp.EL.cubeGain
    exact add_nonneg (Paper.parisiCDF_nonneg s.D.profile.val z)
      (SKUpper.varianceMap s.D z).property.1
  have hcr0 : ∀ z, 0 ≤ SKSharp.EL.cubeRoot s z := by
    intro z
    unfold SKSharp.EL.cubeRoot
    exact Real.rpow_nonneg (hT0 z) _
  have hcs0 : ∀ z, 0 ≤ SKSharp.EL.cubeSingle s v z := by
    intro z
    unfold SKSharp.EL.cubeSingle
    split_ifs
    · exact hT0 z
    · exact mul_nonneg (hG0 z) (hT0 z)
  have hmix0 : ∀ u t, 0 ≤ SKSharp.EL.cubeMixed s u t σ := by
    intro u t
    unfold SKSharp.EL.cubeMixed
    exact mul_nonneg (pow_nonneg (hcr0 _) 2) (hcr0 _)
  have hE0 : 0 ≤ SKSharp.EL.cubeEnvelope s v r.p r.list σ := by
    unfold SKSharp.EL.cubeEnvelope
    exact Finset.sum_nonneg fun u _ => add_nonneg (hcs0 _) (Finset.sum_nonneg fun t _ => hmix0 u t)

  have hsingle : ∀ u ∈ r.slots,
      SKSharp.EL.cubeSingle s v (σ u) ≤ SKSharp.EL.cubeEnvelope s v r.p r.list σ := by
    intro u hu
    unfold SKSharp.EL.cubeEnvelope
    refine le_trans ?_ (Finset.single_le_sum
      (fun u' _ => add_nonneg (hcs0 _) (Finset.sum_nonneg fun t _ => hmix0 u' t)) hu)
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hmix0 u t)

  have hpanel : r.panel s σ =
      r.factor s σ * SKSharp.Heat.Sites.productMoment s.D s.time.1 (fun _ => 1) r.A (r.tree σ) := by
    have hord : (r.R.tree.retimeClocks σ).orderedForks := hsh.order
    have hk : SKSharp.Heat.Sites.endpointProductMoment s.D s.time.1 id (fun _ => 1) r.A
        (r.R.tree.retimeClocks σ) =
        SKSharp.Heat.Sites.productMoment s.D s.time.1 (fun _ => 1) r.A (r.R.tree.retimeClocks σ) :=
      (SKSharp.Heat.Sites.endpointProductMoment_ordered s.D s.time.1 id (fun _ => 1) r.A _ hord).trans
        rfl
    unfold SKSharp.EL.CubicRoute.panel SKSharp.EL.CubicRoute.factor SKSharp.EL.CubicRoute.tree
    unfold SKSharp.Heat.Placement.Route.panel
    unfold SKSharp.Heat.Sites.endpointCubicTest
    try dsimp only
    rw [SKSharp.Heat.Placement.Route.factor_eq]
    simp only [hal, ↓reduceIte]
    rw [hk]
    ring
  rw [hpanel, abs_mul]
  by_cases hlive : SKSharp.EL.cubeLive (r.tree σ) r.A
  · by_cases hcom : ∃ z, ∀ i ∈ r.A, SKSharp.EL.cubeMeet (r.tree σ) i = z
    · obtain ⟨z, hz⟩ := hcom
      obtain ⟨i0, hi0⟩ : r.A.Nonempty := by
        rw [← Finset.card_pos, r.card]
        norm_num
      have hnod : (r.tree σ).labels.Nodup := by
        rw [hsh.names]
        exact (SKSharp.Heat.MarkedNames.active r.A).nodup
      have hfork := SKSharp.Heat.CompactTree.sharedLevel_mem hnod
        (by rw [hsh.names]; exact (SKSharp.Heat.MarkedNames.active_mark r.A i0 false).mpr hi0)
        (by rw [hsh.names]; exact (SKSharp.Heat.MarkedNames.active_mark r.A i0 true).mpr hi0)
        (hlive i0 hi0)
      have hzfork : z ∈ (r.tree σ).forkNodes := by
        rw [← hz i0 hi0]
        exact hfork
      have hprod : ∏ i ∈ r.A, SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) =
          SKSharp.EL.cubeThird s z := by
        have hc : ∏ i ∈ r.A, SKSharp.EL.cubeRoot s (SKSharp.EL.cubeMeet (r.tree σ) i) =
            ∏ i ∈ r.A, SKSharp.EL.cubeRoot s z :=
          Finset.prod_congr rfl fun i hi => by rw [hz i hi]
        rw [hc, Finset.prod_const, r.card]
        unfold SKSharp.EL.cubeRoot
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hT0 z)]
        norm_num
      have hPb : |SKSharp.Heat.Sites.productMoment s.D s.time.1 (fun _ => 1) r.A (r.tree σ)| ≤
          SKSharp.EL.cubeThird s z := (hH hlive).trans_eq hprod
      by_cases h1 : v ≤ SKUpper.cdf s.D z
      · have hsing : SKSharp.EL.cubeSingle s v z = SKSharp.EL.cubeThird s z := by
          unfold SKSharp.EL.cubeSingle
          simp only [h1, ↓reduceIte]
        obtain ⟨u, hu, hσu⟩ := hsh.slots z hzfork
        have hle := hsingle u hu
        rw [hσu] at hle
        refine (mul_le_mul hF hPb (abs_nonneg _) hK).trans ?_
        rw [← hsing]
        exact mul_le_mul_of_nonneg_left hle hK
      · have hzp : z < r.p :=
          not_le.mp (fun h => h1 (hv.trans (Paper.parisiCDF_monotone s.D.profile.val h)))
        have hF' := hF2 z hzfork hzp hlive hz
        have hsing : K * SKSharp.EL.cubeGain s z * SKSharp.EL.cubeThird s z =
            K * SKSharp.EL.cubeSingle s v z := by
          unfold SKSharp.EL.cubeSingle
          simp only [h1, ↓reduceIte]
          ring
        obtain ⟨u, hu, hσu⟩ := hsh.slots z hzfork
        have hle := hsingle u hu
        rw [hσu] at hle
        have h2 := mul_le_mul hF' hPb (abs_nonneg _) (mul_nonneg hK (hG0 z))
        exact h2.trans (hsing.le.trans (mul_le_mul_of_nonneg_left hle hK))
    · have hM' := hM hlive hcom
      exact mul_le_mul hF ((hH hlive).trans hM') (abs_nonneg _) hK
  · unfold SKSharp.EL.cubeLive at hlive
    push Not at hlive
    obtain ⟨i, hi, hsh'⟩ := hlive
    rw [SKSharp.Heat.Sites.productMoment_shareLeaf_zero s.D s.time.1 (fun _ => 1) (r.tree σ) r.A hi hsh',
      abs_zero, mul_zero]
    exact mul_nonneg hK hE0

end SKSharp.EarlyLong.Proofs
