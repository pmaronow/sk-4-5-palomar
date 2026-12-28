module
public import UChargedAppend
public import UPhysicalMomentCS
public import UPhysicalRoot
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper
open scoped Classical ENNReal

namespace SKSharp
noncomputable section

open private original_vertex_level vertexOccurrences_eq_nat scalar_moment_abs_le_one
  scalar_cumulant_abs_le_of_odd_blocks sourcePrefactor_bound
  singleForkAddressOccurrencesV4_nonneg singleForkVertexWeightV4_nonneg far_shell_cdf_le
  from SKUpper.Assemblies.III.SingleForkRawParityV4

theorem twiceTaggedReadout_bound {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) (q : Level)
    {L V : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) (odd : SingleForkOddBlocksOnShellV4 S q L)
    (G : (u : (S.appends q).FirstChoice) → (S.appends q).SecondChoice u → ℝ)
    (hG : ∀ u v, singleForkLegalMoveV4 D (S.appends q).base u →
      singleForkLegalMoveV4 D (u.apply (S.appends q).first).after v →
      singleForkTaggedV4 q ((S.appends q).summand u v) → |G u v| ≤ V) :
    let A := S.appends q
    |sourcePrefactor D false * A.integral (fun u v => let X := A.summand u v
      if singleForkTaggedV4 q X then scalarSourceCumulant D X 0 1 * G u v else 0)| ≤
        (D.β^4/8) * (9198*L*(varianceMap D q : ℝ) + 11184*cdf D q) * V := by
  let A := S.appends q
  obtain ⟨i,hi,hpoint⟩ := original_vertex_level (Marked.singleForkRealizedAppendsV4 q S.choices S.realized)
  let F (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
    let X := A.summand u v
    if singleForkTaggedV4 q X then scalarSourceCumulant D X 0 1 * G u v else 0
  have hq : 0 ≤ (varianceMap D q : ℝ) := (varianceMap D q).property.1
  have hCDF : 0 ≤ cdf D q := Paper.parisiCDF_nonneg D.profile.val q
  have hWeight := chargedTwoAppend_le D clock mass (r := cdf D q/4) (div_nonneg hCDF (by norm_num))
    (show cdf D q ≤ 4*(cdf D q/4) by linarith) A i hi F
    (6*L*(varianceMap D q:ℝ)*V) (6*V) (by positivity) (by positivity) (by
      intro u v hu hv
      let X := A.summand u v
      let B := u.apply A.first
      let a := singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D A.base.skeleton i) u
      let b := singleForkAddressOccurrencesV4 (singleForkVertexWeightV4 D B.after.skeleton (B.keep.vertex i)) v
      have hab : 0 ≤ a+b := by
        exact add_nonneg
          (singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) _)
          (singleForkAddressOccurrencesV4_nonneg (singleForkVertexWeightV4_nonneg D _ _) _)
      change |if singleForkTaggedV4 q X then scalarSourceCumulant D X 0 1 * G u v else 0| ≤
        6*L*(varianceMap D q:ℝ)*V + (6*V)*(a+b)
      by_cases ht : singleForkTaggedV4 q X
      · rw [ite_eq_left ht,abs_mul]
        have hScalar : |scalarSourceCumulant D X 0 1| ≤ 6*L*(varianceMap D q : ℝ) + 6*(a+b) := by
          by_cases hz : a+b = 0
          · obtain ⟨hSingle,hTriple⟩ := odd i hpoint u v hu hv ht.1 ht.2 hz
            have h := scalar_cumulant_abs_le_of_odd_blocks D clock mass X 0 1
              (L*(varianceMap D q:ℝ)) (mul_nonneg hL hq) hSingle hTriple
            rw [hz,mul_zero,add_zero]
            exact h.trans_eq (by ring)
          · obtain ⟨n,hn⟩ := vertexOccurrences_eq_nat D A.base.skeleton i u
            obtain ⟨j,hj⟩ := vertexOccurrences_eq_nat D B.after.skeleton (B.keep.vertex i) v
            change a = (n:ℝ) at hn
            change b = (j:ℝ) at hj
            have hRank : 1 ≤ a+b := by
              rw [hn,hj,← Nat.cast_add] at hz ⊢
              exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by
                intro h
                exact hz (by rw [h,Nat.cast_zero])))
            have hm (l : Finset (Fin 3)) := scalar_moment_abs_le_one D clock mass X 0 1 l
            have h := scalar_cumulant_abs_le_of_odd_blocks D clock mass X 0 1 1 zero_le_one
              (fun l => hm {l}) (hm {0,1,2})
            nlinarith only [h,hRank,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hL) hq]
        exact (mul_le_mul hScalar (hG u v hu hv ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [ite_eq_right ht,abs_zero]
        positivity)
  change |sourcePrefactor D false * A.integral F| ≤ _
  rw [abs_mul]
  refine (mul_le_mul (sourcePrefactor_bound D) hWeight (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem twiceTaggedRawBound {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D)
    (q : Level) {L : ℝ} (hL : 0 ≤ L) (odd : SingleForkOddBlocksOnShellV4 S q L) :
    |S.bothOriginal q| ≤ (D.β^4/8) *
      (9198*L*(varianceMap D q:ℝ) + 11184*cdf D q) * replicaVariance D q := by
  let A := S.appends q
  let G (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
    physicalSourceMoment D (A.summand u v) 0 1 (fun _ => 1)
  unfold SingleForkRealizedSourceV4.bothOriginal
  apply twiceTaggedReadout_bound clock mass S q hL (replicaVariance_nonneg D q) odd G
  intro u v _ _ hTag
  let X := A.summand u v
  let U := u.apply A.first
  let V := v.apply (A.second u)
  have h₁ : X.first.1 ≠ X.first.2 := fun h => U.distinct (V.keep.spin_injective h)
  have h₂ : X.second.1 ≠ X.second.2 := V.distinct
  have hh := physicalSourceMoment_abs_le D hN clock.1.1 clock X 0 1 h₁ h₂
  dsimp only at hh
  rw [hTag.1.1,hTag.2.1] at hh
  exact hh.trans_eq (Real.mul_self_sqrt (replicaVariance_nonneg D q))

theorem twiceTaggedRawFarShellBound {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D)
    {q : Level} {i m : ℕ} {k L : ℝ} (hk : 1 ≤ k)
    (hq : q ∈ farShell D i m k) (hL : 0 ≤ L) (odd : SingleForkOddBlocksOnShellV4 S q L) :
    |S.bothOriginal q| ≤ (D.β^4/8) * (18396*L + 44736) *
      farRadius m * replicaVariance D q := by
  have hφ : (varianceMap D q:ℝ) ≤ 2*farRadius m := hq.2.2.2.2.2.2.le
  have hCDF : cdf D q ≤ 4*farRadius m := far_shell_cdf_le D hk hq
  have hPrice := twiceTaggedRawBound hN clock mass S q hL odd
  have h₁ := mul_le_mul_of_nonneg_left hφ (show 0 ≤ 9198*L by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hCDF (by norm_num : (0:ℝ) ≤ 11184)
  refine hPrice.trans (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)) (replicaVariance_nonneg D q)) ?_)
  exact le_of_eq (by ring)

end
end SKSharp
