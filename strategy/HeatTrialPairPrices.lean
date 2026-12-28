module
public import WeakClock
public import HeatPairCost
public import LowerGlobalFourth
public import LowerLocalMoments

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape SKSharp.Thermal SpinGlass.Targets

namespace SKRow

theorem restOverlap_error {n : ℕ} (hn : 0<n) (u v : Configuration (n+1)) :
    |overlap n (restConfiguration u) (restConfiguration v)-overlap (n+1) u v| ≤ 2/(n+1:ℝ) := by
  let r := overlap n (restConfiguration u) (restConfiguration v)
  let e := Paper.spinSign (u (Fin.last n))*Paper.spinSign (v (Fin.last n))
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (n+1:ℝ) ≠ 0 := by positivity
  have hs : (n:ℝ)*r = ∑ i : Fin n, Paper.spinSign (u i.castSucc)*Paper.spinSign (v i.castSucc) := by
    unfold r overlap restConfiguration
    field_simp
  have he : overlap (n+1) u v = ((n:ℝ)*r+e)/(n+1:ℝ) := by
    rw [overlap,Fin.sum_univ_castSucc,Nat.cast_add,Nat.cast_one,← hs]
    unfold e
    ring
  have he' : r-((n:ℝ)*r+e)/(n+1:ℝ) = (r-e)/(n+1:ℝ) := by field_simp; ring
  have hr : |r| ≤ 1 := abs_overlap_le_one hn _ _
  have hsign (b : Bool) : |Paper.spinSign b| = 1 := by cases b <;> norm_num [Paper.spinSign]
  have hs : |e| = 1 := by simp only [e,abs_mul,hsign,one_mul]
  rw [he,he',abs_div,abs_of_nonneg (by positivity : 0 ≤ (n+1:ℝ))]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)

end SKRow

namespace CompactRow

def castConfiguration {a b : ℕ} (e : a=b) (s : Configuration a) : Configuration b :=
  fun i => s (Fin.cast e.symm i)

theorem overlap_cast {a b : ℕ} (e : a=b) (u v : Configuration a) :
    overlap b (castConfiguration e u) (castConfiguration e v) = overlap a u v := by
  subst b
  rfl

private theorem pairStar_reindex {a b : ℕ} (e : a=b) {β t : ℝ} (hβ : β≠0) (ht : t<1)
    (μ : Paper.ParisiMeasure) (s : ℝ) (q : ClockLevel) (F : Configuration b → Configuration b → ℝ) :
    (∫ z, F z.1 z.2.1 ∂spinLaw (standardSKAnisotropicModel b β t hβ ht) μ s pairStarShape (q,((),((),())))) =
      ∫ z, F (castConfiguration e z.1) (castConfiguration e z.2.1)
        ∂spinLaw (standardSKAnisotropicModel a β t hβ ht) μ s pairStarShape (q,((),((),()))) := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem trial_pairCost_integral (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (m : ℕ) (q : Level) :
    let Q := ofTrial D hn hρ clock
    Q.pairCost D.profile.val m q =
      ∫ z, |Q.pairCharge q (castConfiguration hN z.2.1) (castConfiguration hN z.2.2)|^m ∂replicaLaw D q := by
  let Q := ofTrial D hn hρ clock
  let F : Configuration D.N × Configuration D.N → ℝ := fun v =>
    |Q.pairCharge q (castConfiguration hN v.1) (castConfiguration hN v.2)|^m
  let P := spinLaw (trialCompleted D hρ.1) D.profile.val D.s pairStarShape (q,((),((),())))
  have hmap := pairStar_map_eq_replica D hρ.1 q
  have hF : Measurable F := measurable_of_finite _
  have hPa := integral_map (μ := P) (f := F) pairStarRead_measurable.aemeasurable hF.aestronglyMeasurable
  have hPb := integral_map (μ := replicaLaw D q) (f := F) measurable_snd.aemeasurable hF.aestronglyMeasurable
  change Q.pairCost D.profile.val m q = _
  unfold pairCost
  calc
    _ = ∫ z, F (pairStarRead z) ∂P := pairStar_reindex hN D.positiveBeta.ne' Q.time_range.2
      D.profile.val D.s q (fun u v => |Q.pairCharge q u v|^m)
    _ = ∫ v, F v ∂P.map pairStarRead := hPa.symm
    _ = ∫ v, F v ∂(replicaLaw D q).map Prod.snd := by rw [show P.map pairStarRead = _ from hmap]
    _ = _ := hPb

theorem replicaMoment_integrable (D : Trial) (q : Level) (m : ℕ)
    (F : Configuration D.N × Configuration D.N → ℝ) :
    Integrable (fun z : ForkSample D => |F z.2|^m) (replicaLaw D q) := by
  let _ : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let P : Configuration D.N × Configuration D.N → ℝ := fun v => |F v|^m
  exact (Integrable.of_finite (μ := (replicaLaw D q).map Prod.snd) (f := P)).comp_measurable measurable_snd

set_option backward.isDefEq.respectTransparency false in
theorem trial_pairCost_le (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (m : ℕ) (q : Level) :
    let Q := ofTrial D hn hρ clock
    Q.pairCost D.profile.val m q ≤ (incidentVariance D)^m *
      ((∫ z, |centeredOverlap D q z|^m ∂replicaLaw D q)+
        (2/(D.N:ℝ)+|extendedMean D q-expectedSelfOverlap D q|)^m) := by
  let Q := ofTrial D hn hρ clock
  let δ := 2/(D.N:ℝ)+|extendedMean D q-expectedSelfOverlap D q|
  let X := fun z : ForkSample D => |centeredOverlap D q z|^m
  let H := fun z : ForkSample D => |Q.pairCharge q (castConfiguration hN z.2.1) (castConfiguration hN z.2.2)|^m
  let _ : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hX : Integrable X (replicaLaw D q) := replicaMoment_integrable D q m
    (fun v => overlap D.N v.1 v.2-expectedSelfOverlap D q)
  have hH : Integrable H (replicaLaw D q) := replicaMoment_integrable D q m
    (fun v => Q.pairCharge q (castConfiguration hN v.1) (castConfiguration hN v.2))
  have hδ : 0≤δ := by positivity
  have hL (z : ForkSample D) : H z ≤ (incidentVariance D)^m*(X z+δ^m) := by
    let u := castConfiguration hN z.2.1
    let v := castConfiguration hN z.2.2
    let x := centeredOverlap D q z
    let t := overlap n (SKRow.restConfiguration u) (SKRow.restConfiguration v)-extendedMean D q
    have h : |t| ≤ |x|+δ := by
      have hR := SKRow.restOverlap_error hn u v
      rw [overlap_cast,← show (D.N:ℝ)=(n+1:ℝ) by exact_mod_cast hN] at hR
      dsimp only [t,x,centeredOverlap,δ]
      have he : overlap n (SKRow.restConfiguration u) (SKRow.restConfiguration v)-extendedMean D q =
          (overlap D.N z.2.1 z.2.2-expectedSelfOverlap D q)+
            ((overlap n (SKRow.restConfiguration u) (SKRow.restConfiguration v)-overlap D.N z.2.1 z.2.2) -
              (extendedMean D q-expectedSelfOverlap D q)) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans (add_le_add hR le_rfl)))
    have hm : |(incidentVariance D/2)*t| ≤ incidentVariance D * max |x| δ := by
      rw [abs_mul,abs_of_nonneg (div_nonneg clock.2.1.le (by norm_num))]
      have h₀ : |t| ≤ 2*max |x| δ := h.trans (by linarith [le_max_left |x| δ,le_max_right |x| δ])
      calc
        _ ≤ (incidentVariance D/2)*(2*max |x| δ) := mul_le_mul_of_nonneg_left h₀ (by positivity [clock.2.1])
        _ = _ := by ring
    have hpow : (max |x| δ)^m ≤ |x|^m+δ^m := by
      rw [max_def]
      split
      · exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · exact le_add_of_nonneg_right (pow_nonneg hδ _)
    change |Q.pairCharge q u v|^m ≤ _
    rw [pairCharge, ofTrial_alpha D hn hN hρ clock, ofTrial_center D hn hN hρ clock]
    exact (pow_le_pow_left₀ (abs_nonneg _) hm m).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow (pow_nonneg clock.2.1.le _))
  change Q.pairCost D.profile.val m q ≤ _
  rw [show Q.pairCost D.profile.val m q = _ from trial_pairCost_integral D hn hN hρ clock m q]
  change (∫ z, H z ∂replicaLaw D q) ≤ _
  refine (integral_mono hH ((hX.add (integrable_const _)).const_mul _) hL).trans_eq ?_
  rw [integral_const_mul]
  change (incidentVariance D)^m*(∫ z, X z+δ^m ∂replicaLaw D q) = _
  rw [integral_add hX (integrable_const _),integral_const,probReal_univ,one_smul]

end CompactRow
end
end SKSharp.Heat
