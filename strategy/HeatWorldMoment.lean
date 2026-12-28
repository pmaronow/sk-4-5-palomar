module
public import WeakClock
public import HeatNamedCharge

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree

variable {X : Type} (D : Trial)

theorem namedTrialEndpoint_affine (hρ : 0<D.ρ) (M : Finset X) (T : CompactTree X)
    (F G : Assignment (Configuration D.N) M → ℝ) (a b : ℝ) :
    namedTrialEndpoint D hρ M (fun z => a*F z+b*G z) T =
      a*namedTrialEndpoint D hρ M F T+b*namedTrialEndpoint D hρ M G T := by
  let t := (shapeOf T).1
  let q := CompactShape.mapClocks id t (CompactShape.clip (0:ClockLevel) t (shapeOf T).2)
  let P := spinLaw (trialCompleted D hρ) D.profile.val D.s t q
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ := spinLaw_probability (trialCompleted D hρ) D.profile.val D.s t q
  let read := readNames M (S := Configuration D.N) t
  change (∫ σ, a*F (read σ)+b*G (read σ) ∂P)=a*(∫ σ,F (read σ)∂P)+b*(∫ σ,G (read σ)∂P)
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul]

theorem namedTrialEndpoint_const (hρ : 0<D.ρ) (M : Finset X) (T : CompactTree X) (a : ℝ) :
    namedTrialEndpoint D hρ M (fun _ => a) T=a := by
  let t := (shapeOf T).1
  let q := CompactShape.mapClocks id t (CompactShape.clip (0:ClockLevel) t (shapeOf T).2)
  let P := spinLaw (trialCompleted D hρ) D.profile.val D.s t q
  let _ := spinLaw_probability (trialCompleted D hρ) D.profile.val D.s t q
  change (∫ _σ, a ∂P)=a
  rw [integral_const,probReal_univ,one_smul]

theorem namedTrialEndpoint_mono (hρ : 0<D.ρ) (M : Finset X) (T : CompactTree X)
    (F G : Assignment (Configuration D.N) M → ℝ) (h : ∀ z, F z≤G z) :
    namedTrialEndpoint D hρ M F T≤namedTrialEndpoint D hρ M G T := by
  simpa only [one_mul,zero_mul,add_zero] using
    namedTrialEndpoint_mono_scale D hρ T M F G G 1 0 (by simpa only [one_mul,zero_mul,add_zero] using h)

theorem localPower_nonneg (t : Level) (w : ℝ) (m : ℕ) (σ : PairSpin D) : 0≤localPower D t w m σ := pow_nonneg (abs_nonneg _) _

theorem localPower_one_le (t : Level) (m : ℕ) (σ : PairSpin D) : localPower D t 1 m σ≤(2:ℝ)^m := by
  have h := (abs_sub _ _).trans (add_le_add (abs_vectorOverlap_le_one D.positiveSize σ.1 σ.2)
    ((abs_of_nonneg (mean01 D t).1).trans_le (mean01 D t).2))
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [localPower,div_one,show (1:ℝ)+1=2 by norm_num] using h) m

set_option backward.isDefEq.respectTransparency false in
theorem namedPairPower_offset {n : ℕ} (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree X)
    (ho : T.orderedForks) (hd : T.labels.Nodup) {a b x y : X} (hab : a≠b)
    (ha : a∈T.labels) (hb : b∈T.labels) (hs : ¬T.shareLeaf a b)
    (M : Finset X) (hMa : a∈M) (hMb : b∈M) (t q : Level) (ht : T.sharedLevel a b=t)
    (w : ℝ) (m : ℕ) {U : ℝ} (hU : replicaMoment D t w (2*m)≤U)
    {ε δ : ℝ} (hε : 0≤ε) (hδ : 0≤δ) :
    namedTrialEndpoint D hρ.1 M (namedFour D M a b x y (fun σ τ =>
      (localPower D t w m σ+ε)*(localPower D q 1 4 τ+δ))) T ≤
      namedTrialEndpoint D hρ.1 M (namedFour D M a b x y (fun σ τ =>
        localPower D t w m σ*localPower D q 1 4 τ)) T+δ*(1+U)+ε*(16+δ) := by
  let F (z : Assignment (Configuration D.N) M) := localPower D t w m (readAssignment z a,readAssignment z b)
  let G (z : Assignment (Configuration D.N) M) := localPower D q 1 4 (readAssignment z x,readAssignment z y)
  let E (K : Assignment (Configuration D.N) M → ℝ) := namedTrialEndpoint D hρ.1 M K T
  have hF : E F≤1+U := by
    refine (namedTrialEndpoint_mono_scale D hρ.1 T M F (fun _ => 1) (fun z => (F z)^2) 1 1 (fun z => by nlinarith [sq_nonneg (F z-(1:ℝ)/2)])).trans ?_
    change 1*E (fun _ => 1)+1*E (fun z => (F z)^2)≤_
    have hRead := namedTrialEndpoint_pair_in D hn hN hρ clock hν T ho hd hab ha hb hs
      (fun σ => localPower D t w m σ ^ 2) M hMa hMb
    change E (fun z => (F z)^2) = _ at hRead
    rw [ht] at hRead
    have hPow : (∫ ω, localPower D t w m ω.2 ^ 2 ∂replicaLaw D t) = replicaMoment D t w (2*m) := by
      unfold localPower replicaMoment
      simp only [← pow_mul,Nat.mul_comm m 2]
    have hc : E (fun _ => 1)=1 := namedTrialEndpoint_const D hρ.1 M T _
    rw [hc,hRead,hPow,one_mul,one_mul]
    exact add_le_add_right hU 1
  let R (z : Assignment (Configuration D.N) M) := (F z+ε)*(G z+δ)
  have hR (z : Assignment (Configuration D.N) M) : R z≤1*(F z*G z)+1*(δ*F z+ε*(16+δ)) := by
    have hG : G z≤16 := (localPower_one_le D q 4 _).trans_eq (by norm_num)
    have he := mul_le_mul_of_nonneg_left hG hε
    unfold R
    nlinarith only [he]
  have h := namedTrialEndpoint_mono_scale D hρ.1 T M R (fun z => F z*G z) (fun z => δ*F z+ε*(16+δ)) 1 1 hR
  simp only [one_mul] at h
  have he : E (fun z => δ*F z+ε*(16+δ))≤δ*(1+U)+ε*(16+δ) := by
    have h' := namedTrialEndpoint_affine D hρ.1 M T F (fun _ => ε*(16+δ)) δ 1
    simp only [one_mul] at h'
    change E (fun z => δ*F z+ε*(16+δ))=_ at h'
    have hc : E (fun _ => ε*(16+δ))=ε*(16+δ) := namedTrialEndpoint_const D hρ.1 M T _
    change E (fun z => δ*F z+ε*(16+δ))=δ*E F+E (fun _ => ε*(16+δ)) at h'
    rw [h',hc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hF hδ) _
  change E R≤E (fun z => F z*G z)+δ*(1+U)+ε*(16+δ)
  rw [add_assoc]
  exact h.trans (add_le_add_right he _)

end
end SKSharp.Heat.Spine
