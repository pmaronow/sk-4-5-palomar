module
public import WeakClock
public import HeatRankSingleton
public import HeatRankPoint
public import HeatRankThermal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity
open SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

def paidSingletonEnvelope (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (P J : ℝ)
    (r : Level → ℝ) (z s : Option Level) : ℝ :=
  restMultiplier D m*(paidPairEnvelope D hρ t p w m P J r z s+weightRestError D w m P)

theorem paidSingletonEnvelope_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) {w : ℝ} (hw : 0<w)
    (m : ℕ) {P : ℝ} (hP : 0≤P) (J : ℝ) (r : Level → ℝ) (hr : ∀ q,0≤r q) (z s : Option Level) :
    0 ≤ paidSingletonEnvelope D hρ t p w m P J r z s := by
  exact mul_nonneg (by positivity) (add_nonneg (paidPairEnvelope_nonneg D hD hρ t p w m P J r hr z s)
    (weightRestError_nonneg D hw m hP))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in

theorem trialRanked_birth_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t p : Level} (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hTlevels : T.forkNodes⊆({t,p}:Finset Level))
    (hFt : t∈freeSupport D) (hFp : p∈freeSupport D)
    (i : ℕ) (r : Level → ℝ) (hr₀ : ∀ q,0≤r q) (hr₁ : ∀ q,r q≤1) {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ v∈({t,p}:Finset Level), prescribedCharge D m v J) :
    let Q := ofTrial D hn hρ clock
    let H := localOldRestPower Q t w m a b
    let E := paidSingletonEnvelope D hρ.1 t p w m P J r
    (∀ z, Integrable (fun s => E z (some s)) (freeMeasure D)) →
    Integrable (fun z => price (freeMeasure D) (E (some z))) (freeMeasure D) →
    Q.singleRankFourth D.profile.val (.ofFree D.s (freeMeasure D)) H r T i ≤
      (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2)*price (freeMeasure D) (fun z => price (freeMeasure D) (E z)) := by
  intro Q H E hI hJ'
  let ν := freeMeasure D
  let W := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure W.free := inferInstanceAs (IsFiniteMeasure ν)
  let f (U : CompactTree (Name O)) := r (chargedLevel U i)*Q.powerMoment D.profile.val H {i} (singlePower i 4) U
  let C := ∑ z : O → Configuration n, |H z|
  have hC (z : O → Configuration n) : |H z|≤C := Finset.single_le_sum (fun x _ => abs_nonneg (H x)) (Finset.mem_univ z)
  have hC₀ : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN₀ : ∀ U,0≤Q.powerMoment D.profile.val H {i} (singlePower i 4) U :=
    Q.powerMoment_nonneg _ H (fun _ => by unfold H localOldRestPower; positivity) _ _
  have hF (U : CompactTree (Name O)) : 0≤f U := mul_nonneg (hr₀ _) (hN₀ U)
  have hP₀ : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  have hD : 2≤D.N := by rw [hN]; omega
  have hLeft := CompactWeights.ofFree_agree D.s ν hν
  have hRight : ∀ q, W.right q∈Icc (0:ℝ) 1 := Sites.trialFree_right_range D
  have hsupp : ∀ᵐ q ∂W.free, q∈freeSupport D := Measure.support_mem_ae (μ := ν)
  have HBound (q : Option Level) (U : CompactTree (Name O)) (_ : ChoiceResult (mark i false) 0 T q U)
      (s : Option Level) (V : CompactTree (Name O)) (_ : ChoiceResult (mark i true) 0 U s V) :
      f V≤C*Q.scalarRate^4 := by
    exact ((mul_le_mul_of_nonneg_right (hr₁ _) (hN₀ V)).trans_eq (one_mul _)).trans
      (Spine.CompactRow.powerMoment_single_bound Q _ H hC i V)
  have hPoint (q : Option Level) (U : CompactTree (Name O)) (hU : ChoiceResult (mark i false) 0 T q U)
      (s : Option Level) (V : CompactTree (Name O)) (hV : ChoiceResult (mark i true) 0 U s V)
      (hq : fits (freeSupport D) q) (hs : fits (freeSupport D) s) : f V≤E q s :=
    inserted_singleton_rank_price D hn hN hρ clock hν hT ho hab hO ht hTlevels hFt hFp hq hs hU hV r hr₀ hr₁ hw m hP hJ
  have hRead : Q.rankedMoment D.profile.val r H {i} (fun j => singlePower j 4) = f := by
    funext V
    rw [Q.rankedMoment_sum,Finset.sum_singleton]
  change T.variation W (tags marks {i}) (Q.rankedMoment D.profile.val r H {i} (fun j => singlePower j 4))≤_
  rw [hRead]
  rw [variation_eq_runPositive W hLeft,show tags (marks (O := O)) ({i}:Labels) = [mark i false,mark i true] by simp [tags,marks]]
  exact choosePositive_pair_price_ae W hRight _ _ 0 T ho hLive f hF (mul_nonneg hC₀ (by positivity)) E
    (paidSingletonEnvelope_nonneg D hD hρ.1 t p hw m hP₀ J r hr₀) hI hJ' (freeSupport D) hsupp HBound hPoint

end
end SKSharp.Heat.Spine
