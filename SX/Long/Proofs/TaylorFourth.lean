module
public import SX.Long.Statements.TaylorRest

@[expose] public section

open Filter MeasureTheory Set SKUpper
open QuantitativePaper
open scoped Classical ENNReal BigOperators

namespace SKSharp.Long.Proofs

open SKSharp.Long.Taylor
open Heat Heat.CompactRow Heat.MarkedNames Heat.Sites Heat.SKRow.Schedule Cavity UpperFlank

private theorem fourth_cut_error_le {d : Row} (hB : Base d) (hn : 2 ≤ d.D.N) :
    (2 / (d.D.N : ℝ)) ^ 4 ≤ 16 * d.β ^ 2 / d.M := by
  have hN : 0 < (d.D.N : ℝ) := by positivity
  have hM : 0 < d.M := hB.signs.1
  have hN1 : (1 : ℝ) ≤ (d.D.N : ℝ) := by exact_mod_cast (by omega : 1 ≤ d.D.N)
  have hMbound : d.M ≤ (d.D.N : ℝ) * d.β ^ 2 := by
    change (d.D.N : ℝ) * fieldSpeed d.D.β d.D.ρ ≤ (d.D.N : ℝ) * d.β ^ 2
    rw [fieldSpeed, d.hDB]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt d.ht.2) (sq_nonneg d.β)) hN.le).trans_eq (by ring)
  have hinv : (1 : ℝ) / (d.D.N : ℝ) ≤ d.β ^ 2 / d.M := by
    apply (div_le_div_iff₀ hN hM).2
    nlinarith [hMbound]
  have hratio : (1 : ℝ) / (d.D.N : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hN).2
    simpa [one_mul] using hN1
  have hpow : ((1 : ℝ) / (d.D.N : ℝ)) ^ 4 ≤ (1 : ℝ) / (d.D.N : ℝ) := by
    calc
      _ = ((1 : ℝ) / (d.D.N : ℝ)) * ((1 : ℝ) / (d.D.N : ℝ)) ^ 3 := by ring
      _ ≤ ((1 : ℝ) / (d.D.N : ℝ)) * 1 := by
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hratio) (by positivity)
      _ = _ := by ring
  calc
    _ = 16 * ((1 : ℝ) / (d.D.N : ℝ)) ^ 4 := by ring
    _ ≤ 16 * ((1 : ℝ) / (d.D.N : ℝ)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ 16 * (d.β ^ 2 / d.M) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ = _ := by ring

private theorem incidentVariance_four_le {d : Row} (hn : 2 ≤ d.D.N) :
    incidentVariance d.D ^ 4 ≤ d.β ^ 8 := by
  have hN : 0 < (d.D.N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (d.D.N : ℝ) := by exact_mod_cast (by omega : 1 ≤ d.D.N)
  have htime0 : 0 ≤ oldTime d.D := by
    unfold SKUpper.oldTime
    linarith [d.ht.2]
  have htime1 : oldTime d.D ≤ 1 := by
    unfold SKUpper.oldTime
    linarith [d.ht.1]
  have hratio0 : 0 ≤ ((d.D.N : ℝ) - 1) / (d.D.N : ℝ) :=
    div_nonneg (by linarith) hN.le
  have hratio1 : ((d.D.N : ℝ) - 1) / (d.D.N : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hN).2
    linarith
  have hprod : oldTime d.D * (((d.D.N : ℝ) - 1) / (d.D.N : ℝ)) ≤ 1 := by
    calc
      _ ≤ oldTime d.D * 1 := mul_le_mul_of_nonneg_left hratio1 htime0
      _ ≤ 1 := by simpa using htime1
  have hα : incidentVariance d.D ≤ d.D.β ^ 2 := by
    unfold incidentVariance
    calc
      _ = d.D.β ^ 2 * (oldTime d.D * (((d.D.N : ℝ) - 1) / (d.D.N : ℝ))) := by ring
      _ ≤ d.D.β ^ 2 * 1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = d.D.β ^ 2 := by ring
  have hα0 : 0 ≤ incidentVariance d.D := d.hc.2.1.le
  calc
    _ ≤ (d.D.β ^ 2) ^ 4 := pow_le_pow_left₀ hα0 hα 4
    _ = d.β ^ 8 := by rw [d.hDB]; ring

private theorem taylor_moment_nonneg (d : Row) (q : Level) : 0 ≤ m d 4 q := by
  unfold SKSharp.Long.Taylor.m SKUpper.momentPower
  exact integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)

public theorem TaylorFourth : SKSharp.Long.Taylor.FourthStatement := by
  intro norm
  unfold Across
  intro β hβ K R hR
  let C : ℝ := max 1 (max (2 * β ^ 8) (32 * β ^ 10))
  refine ⟨C, 0, ?_, ?_, ?_⟩
  · exact le_max_left _ _
  · exact le_rfl
  · filter_upwards [eventually_ge_atTop 2] with n hn
    intro d hdβ hdK hdR hdN t ht hB hCut
    have htC : C ≤ t := by simpa [C] using ht
    have hN : 2 ≤ d.D.N := by rw [hdN]; exact hn
    rcases hB.signs with ⟨hMpos, _, _, hHpos, _, _⟩
    have hNorm := norm.1 d.D d.m d.hm d.size d.ht d.hc d.geo.mass
    rcases hNorm with ⟨_, _, hAtoms, _, _, _, _, _, hCenters⟩
    intro z hz i T hOrdered hLabels hFork
    let Q : CompactRow d.m := CompactRow.ofTrial d.D d.hm d.ht d.hc
    let f : (O → Configuration d.m) → ℝ := fun w => |SKSharp.Long.Taylor.clip d z d.m w|
    by_cases hs : T.shareLeaf (mark i false) (mark i true)
    · simp only [shared, hs]
      change d.Q.powerMoment d.D.profile.val f {i} (singlePower i 4) T = 0
      exact Heat.Spine.singleCharge_shared_zero d.Q d.D.profile.val f T i hs
    · simp only [shared, hs]
      change d.Q.powerMoment d.D.profile.val f {i} (singlePower i 4) T ≤
        t * d.H * (m d 4 (markedLevel T i) + 1 / d.M)
      let q : Level := T.sharedLevel (mark i false) (mark i true)
      let M : Finset (Name O) := active (O := O) {i}
      have hLabelsN : T.labels.Nodup := by
        rw [hLabels]
        exact (active {i}).nodup
      have hX : mark i false ∈ T.labels := by
        rw [hLabels]
        exact Finset.mem_val.mpr ((active_mark {i} i false).mpr (Finset.mem_singleton_self i))
      have hY : mark i true ∈ T.labels := by
        rw [hLabels]
        exact Finset.mem_val.mpr ((active_mark {i} i true).mpr (Finset.mem_singleton_self i))
      have hqSupport : q ∈ freeSupport d.D := by
        apply hFork q
        exact Heat.CompactTree.sharedLevel_mem hLabelsN hX hY hs
      have hCenter := (hCenters q hqSupport).2.1
      have hMean : extendedMean d.D q = expectedSelfOverlap d.D q := by
        calc
          _ = Q.center q := (CompactRow.ofTrial_center d.D d.hm d.size d.ht d.hc q).symm
          _ = _ := hCenter
      have hα4 := incidentVariance_four_le (d := d) hN
      have hCutAt (w : O → Configuration d.m) :
          |SKSharp.Long.Taylor.clip d z d.m w| ≤ 2 * d.H :=
        (hCut z hz).1 w
      have hDom :
          Q.powerMoment d.D.profile.val f {i} (singlePower i 4) T ≤
            2 * d.H * Q.powerMoment d.D.profile.val (fun _ : O → Configuration d.m => 1)
              {i} (singlePower i 4) T := by
        rw [Q.powerMoment_single_named d.D.profile.val f (Finset.mem_singleton_self i) 4 T,
          Q.powerMoment_single_named d.D.profile.val (fun _ : O → Configuration d.m => 1)
            (Finset.mem_singleton_self i) 4 T,
          CompactRow.ofTrial_namedEndpoint d.D d.hm d.size d.ht d.hc T M,
          CompactRow.ofTrial_namedEndpoint d.D d.hm d.size d.ht d.hc T M]
        have hmono := Heat.Spine.namedTrialEndpoint_mono_scale d.D d.ht.1 T M
          (fun v => Q.pairPowerTest f i 4 T (fun x => castConfiguration d.size (v x)))
          (fun v => Q.pairPowerTest (fun _ : O → Configuration d.m => 1) i 4 T
            (fun x => castConfiguration d.size (v x)))
          (fun v => Q.pairPowerTest (fun _ : O → Configuration d.m => 1) i 4 T
            (fun x => castConfiguration d.size (v x))) (2 * d.H) 0 (by
              intro v
              unfold CompactRow.pairPowerTest
              simp only [one_mul, zero_mul, add_zero]
              refine mul_le_mul_of_nonneg_right
                (hCutAt (oldReadOn M (fun x => castConfiguration d.size (v x)))) ?_
              exact pow_nonneg (abs_nonneg _) _)
        simpa only [zero_mul, add_zero] using hmono
      let a : O := (some 0, false)
      let b : O := (some 0, true)
      have ha : Sum.inl a ∈ M := active_original {i} a
      have hb : Sum.inl b ∈ M := active_original {i} b
      have hx : mark i false ∈ M := (active_mark {i} i false).mpr (Finset.mem_singleton_self i)
      have hy : mark i true ∈ M := (active_mark {i} i true).mpr (Finset.mem_singleton_self i)
      have hCharge :
          Q.powerMoment d.D.profile.val (fun _ : O → Configuration d.m => 1)
            {i} (singlePower i 4) T =
          ∫ ω, |Q.pairCharge q (castConfiguration d.size ω.2.1)
            (castConfiguration d.size ω.2.2)| ^ 4 ∂replicaLaw d.D q := by
        have hzero : Heat.Spine.localOldRestPower Q q 1 0 a b =
            (fun _ : O → Configuration d.m => 1) := by
          funext w
          simp [Heat.Spine.localOldRestPower]
        rw [← hzero, Heat.Spine.singleCharge_namedFour d.D d.hm d.size d.ht d.hc T a b i q 1 0 hs M ha hb hx hy]
        let G : Configuration d.D.N × Configuration d.D.N → ℝ := fun τ =>
          |Q.pairCharge q (castConfiguration d.size τ.1) (castConfiguration d.size τ.2)| ^ 4
        have hMarg := Heat.Spine.namedTrialEndpoint_pair_in d.D d.hm d.size d.ht d.hc hAtoms
          T hOrdered hLabelsN (mark_distinct i) hX hY hs G M hx hy
        simp only [Heat.Spine.localRestPower, pow_zero, one_mul]
        change Heat.Spine.namedTrialEndpoint d.D d.ht.1 M
          (fun v => G (readAssignment v (mark i false), readAssignment v (mark i true))) T = _
        exact hMarg
      have hCost := Heat.CompactRow.trial_pairCost_le d.D d.hm d.size d.ht d.hc 4 q
      have hCost' : Q.pairCost d.D.profile.val 4 q ≤
          incidentVariance d.D ^ 4 * (m d 4 q + (2 / (d.D.N : ℝ)) ^ 4) := by
        simpa [SKSharp.Long.Taylor.m, SKUpper.momentPower, centeredOverlap, hMean] using hCost
      have hChargeCost : Q.powerMoment d.D.profile.val (fun _ : O → Configuration d.m => 1)
          {i} (singlePower i 4) T ≤
          incidentVariance d.D ^ 4 * (m d 4 q + (2 / (d.D.N : ℝ)) ^ 4) := by
        rw [hCharge, ← Heat.CompactRow.trial_pairCost_integral d.D d.hm d.size d.ht d.hc 4 q]
        exact hCost'
      have herror := fourth_cut_error_le (d := d) hB hN
      have herrorβ : (2 / (d.D.N : ℝ)) ^ 4 ≤ 16 * β ^ 2 / d.M := by
        simpa [hdβ] using herror
      have hmpos : 0 ≤ m d 4 q := taylor_moment_nonneg d q
      have hαnonneg : 0 ≤ incidentVariance d.D := d.hc.2.1.le
      have hcoeff1 : 2 * incidentVariance d.D ^ 4 ≤ t := by
        have hC1 : 2 * β ^ 8 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        have hα4β : incidentVariance d.D ^ 4 ≤ β ^ 8 := by simpa [hdβ] using hα4
        have hβ8 : 2 * incidentVariance d.D ^ 4 ≤ 2 * β ^ 8 := by nlinarith [hα4β]
        exact hβ8.trans (hC1.trans htC)
      have hcoeff2 : 32 * incidentVariance d.D ^ 4 * β ^ 2 ≤ t := by
        have hC2 : 32 * β ^ 10 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        have hα4β : incidentVariance d.D ^ 4 ≤ β ^ 8 := by simpa [hdβ] using hα4
        have hβ10 : 32 * incidentVariance d.D ^ 4 * β ^ 2 ≤ 32 * β ^ 10 := by
          have hβpos : 0 ≤ β ^ 2 := sq_nonneg β
          nlinarith [mul_le_mul_of_nonneg_right hα4β hβpos]
        exact hβ10.trans (hC2.trans htC)
      calc
        _ ≤ 2 * d.H * Q.powerMoment d.D.profile.val (fun _ : O → Configuration d.m => 1)
              {i} (singlePower i 4) T := hDom
        _ ≤ 2 * d.H * (incidentVariance d.D ^ 4 * (m d 4 q + (2 / (d.D.N : ℝ)) ^ 4)) :=
          mul_le_mul_of_nonneg_left hChargeCost (by positivity [hHpos])
        _ ≤ t * d.H * (m d 4 q + 1 / d.M) := by
          have hfirst : 2 * d.H * incidentVariance d.D ^ 4 * m d 4 q ≤
              t * d.H * m d 4 q := by
            calc
              _ = (2 * incidentVariance d.D ^ 4 * d.H) * m d 4 q := by ring
              _ ≤ (t * d.H) * m d 4 q :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff1 (le_of_lt hHpos)) hmpos
              _ = _ := by ring
          have hsecond : 2 * d.H * incidentVariance d.D ^ 4 * (2 / (d.D.N : ℝ)) ^ 4 ≤
              t * d.H * (1 / d.M) := by
            calc
              _ ≤ 2 * d.H * incidentVariance d.D ^ 4 * (16 * β ^ 2 / d.M) :=
                mul_le_mul_of_nonneg_left herrorβ
                  (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hHpos))
                    (pow_nonneg hαnonneg _))
              _ = (32 * incidentVariance d.D ^ 4 * β ^ 2) * d.H * (1 / d.M) := by ring
              _ ≤ t * d.H * (1 / d.M) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff2 (le_of_lt hHpos)) (by positivity [hMpos])
          have hsum := add_le_add hfirst hsecond
          calc
            _ = (2 * d.H * incidentVariance d.D ^ 4 * m d 4 q) +
                (2 * d.H * incidentVariance d.D ^ 4 * (2 / (d.D.N : ℝ)) ^ 4) := by ring
            _ ≤ t * d.H * m d 4 q + t * d.H * (1 / d.M) := hsum
            _ = _ := by ring

end SKSharp.Long.Proofs
