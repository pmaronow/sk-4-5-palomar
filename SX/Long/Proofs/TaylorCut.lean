module
public import SX.Long.Statements.TaylorRest

namespace SKSharp.Heat.Sites

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical
open CompactShape Thermal
open SpinGlass.Targets CompactRow
open Cavity MarkedNames SKRow.Schedule
open Spine

private theorem orig_const_eval {n : ℕ} {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (c : ℝ) (T : CompactTree (Name O)) : original Q μ (fun _ => c) T = c := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration (n+1)) t
  let _ := spinLaw_probability Q.physicalModel μ Q.floor t
    (mapClocks id t (CompactShape.clip 0 t q))
  unfold original endpointValue
  dsimp only
  rw [integral_const, probReal_univ, one_smul]

end SKSharp.Heat.Sites

namespace SKSharp.Long.Proofs

private theorem clip_abs_le' (H x : ℝ) (hH : 0 ≤ H) : |SKUpper.clip H x| ≤ H := by
  unfold SKUpper.clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_sub_le' (H x y : ℝ) :
    |SKUpper.clip H x - SKUpper.clip H y| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_abs (min H x) (min H y) (-H)
  have h2 := abs_min_sub_min_le_max H x H y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h2
  unfold SKUpper.clip
  rw [max_comm (-H) (min H x), max_comm (-H) (min H y)]
  exact h1.trans h2

private theorem clipMean_abs_le' (D : SKUpper.Trial) (H : ℝ) (hH : 0 ≤ H) (q : SKUpper.Level) :
    |SKSharp.UpperFlank.clipMeanAt D H q| ≤ H := by
  unfold SKSharp.UpperFlank.clipMeanAt
  exact SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le D H
    (fun z => SKSharp.UpperFlank.pairClipAt_abs_le D hH q z)

private theorem centered_abs_le' (D : SKUpper.Trial) (H x : ℝ) (hH : 0 ≤ H) (q : SKUpper.Level) :
    |SKUpper.clip H x - SKSharp.UpperFlank.clipMeanAt D H q| ≤ 2 * H := by
  have h1 := abs_le.mp (clip_abs_le' H x hH)
  have h2 := abs_le.mp (clipMean_abs_le' D H hH q)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem clip_del_le' (m : ℕ) (hm : 0 < m) (H E M : ℝ) (σ τ : Fin (m+1) → Bool) :
    |(SKUpper.clip H (QuantitativePaper.overlap m (SKSharp.Heat.SKRow.restConfiguration σ)
        (SKSharp.Heat.SKRow.restConfiguration τ) - E) - M)
      - (SKUpper.clip H (QuantitativePaper.overlap (m+1) σ τ - E) - M)| ≤ 2 / ((m:ℝ) + 1) := by
  have e0 : ∀ a b : ℝ, (a - M) - (b - M) = a - b := fun a b => by ring
  rw [e0]
  refine (clip_sub_le' H _ _).trans ?_
  have e1 : QuantitativePaper.overlap m (SKSharp.Heat.SKRow.restConfiguration σ)
      (SKSharp.Heat.SKRow.restConfiguration τ) - E - (QuantitativePaper.overlap (m+1) σ τ - E)
      = QuantitativePaper.overlap m (SKSharp.Heat.SKRow.restConfiguration σ)
        (SKSharp.Heat.SKRow.restConfiguration τ) - QuantitativePaper.overlap (m+1) σ τ := by ring
  rw [e1]
  exact SKSharp.Heat.SKRow.restOverlap_error hm σ τ

private theorem rank_le_one (N ρ : ℝ) (hN : 1 ≤ N) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (N ^ (-(1/5:ℝ))) * (ρ / (N ^ (-(1/5:ℝ)))^2) ^ (1/250:ℝ) ≤ 1 := by
  have hN0 : 0 < N := by linarith
  have he0 : 0 < N ^ (-(1/5:ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hy0 : 0 < N ^ (2/5:ℝ) := Real.rpow_pos_of_pos hN0 _
  have hy2 : (N ^ (-(1/5:ℝ)))^2 * N ^ (2/5:ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    norm_num
  have hm : N ^ (2/5:ℝ) * (N ^ (-(1/5:ℝ)))^2 = 1 := by rw [mul_comm]; exact hy2
  have hA : ρ / (N ^ (-(1/5:ℝ)))^2 ≤ N ^ (2/5:ℝ) := by
    rw [div_le_iff₀ (pow_pos he0 2)]
    linarith [hm, hρ1]
  have hA0 : 0 ≤ ρ / (N ^ (-(1/5:ℝ)))^2 := div_nonneg hρ0.le (sq_nonneg _)
  have h1 : (ρ / (N ^ (-(1/5:ℝ)))^2) ^ (1/250:ℝ) ≤ (N ^ (2/5:ℝ)) ^ (1/250:ℝ) :=
    Real.rpow_le_rpow hA0 hA (by norm_num)
  have h2 : (N ^ (2/5:ℝ)) ^ (1/250:ℝ) = N ^ (1/625:ℝ) := by
    rw [← Real.rpow_mul hN0.le]
    norm_num
  calc (N ^ (-(1/5:ℝ))) * (ρ / (N ^ (-(1/5:ℝ)))^2) ^ (1/250:ℝ)
      ≤ (N ^ (-(1/5:ℝ))) * N ^ (1/625:ℝ) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) he0.le
    _ = N ^ (-(1/5:ℝ) + 1/625) := (Real.rpow_add hN0 _ _).symm
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)

private theorem H_le_one (d : SKSharp.Long.Row) : d.H ≤ 1 := by
  have hN : (1:ℝ) ≤ (d.D.N : ℝ) := by
    rw [d.size, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.cast_nonneg d.m : (0:ℝ) ≤ d.m)]
  have hH : d.H = (d.D.N : ℝ) ^ (-(1/5:ℝ)) * (d.D.ρ / ((d.D.N : ℝ) ^ (-(1/5:ℝ)))^2) ^ (1/250:ℝ) :=
    rfl
  rw [hH]
  exact rank_le_one _ _ hN d.ht.1 d.ht.2.le

private theorem cut_main (d : SKSharp.Long.Row) (β t : ℝ) (hβd : d.β = β)
    (ht : 2 + 2 * β ^ 2 ≤ t) (hB : SKSharp.Long.Taylor.Base d) :
    SKSharp.Long.Taylor.Cut d t := by
  unfold SKSharp.Long.Taylor.Cut
  have hH0 : 0 < d.H := hB.signs.2.2.2.1
  have hH1 : d.H ≤ 1 := H_le_one d
  have hα0 : 0 ≤ d.Q.alpha := d.Q.alpha_pos.le
  have hbeta : d.Q.beta = β := by
    show d.D.β = β
    rw [d.hDB, hβd]
  have hαβ : d.Q.alpha ≤ β ^ 2 := by
    have h := SKSharp.Heat.Sites.alpha_le d.Q
    rw [hbeta] at h
    exact h
  have hαH : d.Q.alpha * d.H ≤ β ^ 2 := (mul_le_of_le_one_right hα0 hH1).trans hαβ
  have hNc : (d.D.N : ℝ) = (d.m : ℝ) + 1 := by
    rw [d.size, Nat.cast_add, Nat.cast_one]
  intro z _
  dsimp only
  refine ⟨fun w => centered_abs_le' d.D d.H _ hH0.le z.2,
    fun w => centered_abs_le' d.D d.H _ hH0.le z.2, ?_, ?_, ?_, ?_⟩
  · unfold SKSharp.Heat.Sites.Casts
    intro w
    exact congrArg
      (fun x : ℝ => SKUpper.clip d.H (x - SKUpper.expectedSelfOverlap d.D z.2)
        - SKSharp.UpperFlank.clipMeanAt d.D d.H z.2)
      (SKSharp.Heat.CompactRow.overlap_cast d.size (w (some 0, false)) (w (some 0, true)))
  · unfold SKSharp.Heat.Sites.Invariant
    intro π w
    unfold SKSharp.Long.Taylor.clip
    dsimp only
    rw [SKSharp.Heat.Sites.overlap_eq]
  · unfold SKSharp.Heat.Sites.IgnoresMovingPair
    intro z1 z2 hz
    have h1 := hz (some 0, false) (by simp [SKSharp.Long.Taylor.a])
      (by simp [SKSharp.Long.Taylor.b])
    have h2 := hz (some 0, true) (by simp [SKSharp.Long.Taylor.a])
      (by simp [SKSharp.Long.Taylor.b])
    unfold SKSharp.Long.Taylor.seed SKSharp.Long.args
    dsimp only
    rw [h1, h2]
  · have hG : ∀ w, |SKSharp.Long.Taylor.clip d z (d.m+1) w| ≤ 2 * d.H :=
      fun w => centered_abs_le' d.D d.H _ hH0.le z.2
    have hpt : ∀ w, SKSharp.Heat.Sites.errorTest d.Q (SKSharp.Long.Taylor.clip d z d.m)
        (SKSharp.Long.Taylor.clip d z (d.m+1)) w
        ≤ (2 + 2 * (d.Q.alpha * d.H)) / ((d.m : ℝ) + 1) := by
      intro w
      unfold SKSharp.Heat.Sites.errorTest
      have h1 : |SKSharp.Long.Taylor.clip d z d.m (SKSharp.Heat.SKRow.restConfiguration ∘ w)
          - SKSharp.Long.Taylor.clip d z (d.m+1) w| ≤ 2 / ((d.m:ℝ)+1) :=
        clip_del_le' d.m d.hm d.H (SKUpper.expectedSelfOverlap d.D z.2)
          (SKSharp.UpperFlank.clipMeanAt d.D d.H z.2) (w (some 0, false)) (w (some 0, true))
      have h2 := hG w
      have h3 : d.Q.alpha / ((d.m:ℝ)+1) * |SKSharp.Long.Taylor.clip d z (d.m+1) w|
          ≤ d.Q.alpha / ((d.m:ℝ)+1) * (2 * d.H) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hα0 (by positivity))
      have e : 2 / ((d.m:ℝ)+1) + d.Q.alpha / ((d.m:ℝ)+1) * (2 * d.H)
          = (2 + 2 * (d.Q.alpha * d.H)) / ((d.m:ℝ)+1) := by ring
      linarith [h1, h3, e]
    have hc : SKSharp.Heat.Sites.siteError d.Q d.D.profile.val (SKSharp.Long.Taylor.clip d z d.m)
        (SKSharp.Long.Taylor.clip d z (d.m+1)) (SKSharp.Long.Taylor.oldTree d z)
        ≤ (2 + 2 * (d.Q.alpha * d.H)) / ((d.m : ℝ) + 1) :=
      (SKSharp.Heat.Sites.original_mono d.Q d.D.profile.val (SKSharp.Long.Taylor.oldTree d z)
        (G := fun _ => (2 + 2 * (d.Q.alpha * d.H)) / ((d.m : ℝ) + 1)) hpt).trans_eq
        (SKSharp.Heat.Sites.orig_const_eval d.Q d.D.profile.val _ _)
    refine hc.trans ?_
    rw [hNc]
    exact div_le_div_of_nonneg_right (by linarith [hαH, ht]) (by positivity)

public theorem TaylorCut : SKSharp.Long.Taylor.CutStatement := by
  unfold SKSharp.Long.Taylor.CutStatement SKSharp.Long.Across
  intro β _ K R _
  refine ⟨2 + 2 * β ^ 2, 0, by nlinarith [sq_nonneg β], le_rfl,
    Filter.Eventually.of_forall fun n d hdβ _ _ _ t ht hB => ?_⟩
  rw [Real.rpow_zero, mul_one] at ht
  exact cut_main d β t hdβ ht hB

end SKSharp.Long.Proofs
