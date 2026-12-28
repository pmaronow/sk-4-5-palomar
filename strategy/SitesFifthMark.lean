module
public import WeakClock
public import SitesListMajorant

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Spine MarkedNames Cavity CompactRow SKSharp.Path SKSharp.Moving
variable (D : Trial) {O : Type} [Fintype O] {ι : Type*} [Fintype ι]
    {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]
    {T : Y → CompactTree (Name O)} {a b : ι → O} {u : ι → Y → Level}
    {ℓ : ℕ} {J P W : ℝ}
variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ z, freeMeasure D {z} = 0)

variable {δ ε C : ℝ}

def markThreshold (D : Trial) (δ : ℝ) := incidentVariance D * (δ + 2 / (D.N:ℝ))

def HasTail (D : Trial) (δ ε : ℝ) : Prop :=
  ∀ q ∈ freeSupport D, (replicaLaw D q).real {ω | δ < |centeredOverlap D q ω|} ≤ ε

include hN in
theorem charge_small (q : Level) (hq : q ∈ freeSupport D) (x y : Configuration D.N)
    (h : |overlap D.N x y - expectedSelfOverlap D q| ≤ δ) :
    let Q := ofTrial D hn hρ clock
    |Q.pairCharge q (castConfiguration hN x) (castConfiguration hN y)| ≤ markThreshold D δ := by
  have h₁ := trial_rest_weight D hn hN hρ clock q hq zero_lt_one 1 x y
  simp only [pow_one,div_one,mul_one] at h₁
  have h₂ : 0 ≤ incidentVariance D/2 := half_pos clock.2.1 |>.le
  dsimp only
  unfold pairCharge markThreshold
  rw [ofTrial_alpha D hn hN hρ clock,abs_mul,abs_of_nonneg h₂]
  exact (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_left h _) (by norm_num))) h₂).trans_eq
    (by ring)

def badPair (q : Level) (δ : ℝ) (x : PairSpin D) :=
  if δ < |overlap D.N x.1 x.2 - expectedSelfOverlap D q| then (1:ℝ) else 0

theorem badPair_integral (q : Level) :
    (∫ z, badPair D q δ z.2 ∂replicaLaw D q) =
    (replicaLaw D q).real {ω | δ < |centeredOverlap D q ω|} := by
  let S := {ω | δ < |centeredOverlap D q ω|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (centeredOverlap_measurable D q).abs
  have h : (fun z : ForkSample D => badPair D q δ z.2) = S.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp only [Set.indicator,S,mem_ofPred_eq,badPair,centeredOverlap]
    rfl
  rw [h,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]

include hn hN hν in
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem fifth_small (hδ : 0≤δ) (hε : 0≤ε) (hTail : HasTail D δ ε)
    (i : ℕ) (V : CompactTree (Name O)) (ho : V.orderedForks)
    (hl : V.labels = (active (O := O) {i}).val) (hs : ∀ q ∈ V.forkNodes, q ∈ freeSupport D)
    (H : (O → Configuration n) → ℝ) (hH : ∀ z, 0≤H z) (hC : 0≤C) (hB : ∀ z, H z ≤ C) :
    let Q := ofTrial D hn hρ clock
    Q.powerMoment D.profile.val H {i} (singlePower i 5) V ≤
      markThreshold D δ * Q.powerMoment D.profile.val H {i} (singlePower i 4) V +
      C * Q.scalarRate^5 * ε := by
  intro Q
  have hRate := Q.scalarRate_pos.le
  have hD : 0 ≤ markThreshold D δ := mul_nonneg clock.2.1.le (by positivity)
  let M := active (O := O) {i}
  let X := mark (O := O) i false
  let Y := mark (O := O) i true
  have hx : X ∈ M := (active_mark {i} i false).mpr (Finset.mem_singleton_self _)
  have hy : Y ∈ M := (active_mark {i} i true).mpr (Finset.mem_singleton_self _)
  let q := V.sharedLevel X Y
  by_cases hS : V.shareLeaf (mark i false) (mark i true)
  · rw [singleCharge_shared_zero Q D.profile.val _ V i hS,Q.powerMoment_single_named _ H (Finset.mem_singleton_self i)]
    unfold namedEndpoint endpointValue
    dsimp only
    simp only [pairPowerTest,compactRestPair,ite_eq_left hS,abs_zero,zero_pow (by decide : (5:ℕ)≠0),
      mul_zero,integral_zero,zero_add]
    positivity
  have hX : X∈V.labels := hl ▸ hx
  have hY : Y∈V.labels := hl ▸ hy
  have hd : V.labels.Nodup := hl ▸ M.nodup
  have hq : q ∈ freeSupport D := hs _ (CompactTree.sharedLevel_mem hd hX hY hS)
  have hBad := namedTrialEndpoint_pair_in D hn hN hρ clock hν V ho hd (mark_distinct i) hX hY hS
    (badPair D q δ) M hx hy
  rw [badPair_integral] at hBad
  rw [Q.powerMoment_single_named _ H (Finset.mem_singleton_self i),Q.powerMoment_single_named _ H (Finset.mem_singleton_self i),
    ofTrial_namedEndpoint D hn hN hρ clock, ofTrial_namedEndpoint D hn hN hρ clock]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hBad.trans_le (hTail q hq))
    (mul_nonneg hC (pow_nonneg hRate _))))
  apply namedTrialEndpoint_mono_scale
  intro z
  have hread (x : Name O) (hm : x ∈ M) :
      readAssignment (fun k => castConfiguration hN (z k)) x = castConfiguration hN (readAssignment z x) := by
    rw [read_mem _ hm,read_mem _ hm]
  let x := readAssignment z X
  let y := readAssignment z Y
  let R := |Q.pairCharge q (castConfiguration hN x) (castConfiguration hN y)|
  let w := SKRow.Schedule.oldReadOn M (fun k => castConfiguration hN (z k))
  unfold pairPowerTest compactRestPair
  simp only [ite_eq_right hS]
  rw [hread _ hx,hread _ hy]
  change H w * R^5 ≤ markThreshold D δ*(H w * R^4) + C * Q.scalarRate^5 * badPair D q δ (x,y)
  unfold badPair
  dsimp only
  split
  · rw [mul_one]
    exact (mul_le_mul (hB w) (pow_le_pow_left₀ (abs_nonneg _) (Q.abs_pairCharge_le q _ _) _) (by positivity)
      hC).trans (le_add_of_nonneg_left (mul_nonneg hD (mul_nonneg (hH _) (by unfold R; positivity))))
  · next hv =>
    rw [mul_zero,add_zero,pow_succ,←mul_assoc,mul_comm (markThreshold D δ)]
    exact mul_le_mul_of_nonneg_left (charge_small D hn hN hρ clock q hq x y (le_of_not_gt hv))
      (mul_nonneg (hH _) (by unfold R; positivity))

end
end SKSharp.Heat.Sites
