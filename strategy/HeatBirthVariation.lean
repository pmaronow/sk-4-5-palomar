module
public import WeakClock
public import HeatSingletonPrice
public import HeatDummyVariation
public import SpineLabels

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

def singletonEnvelope (hρ : 0<D.ρ) (t p : Level) (w : ℝ) (m : ℕ) (P J : ℝ) (z s : Option Level) : ℝ :=
  restMultiplier D m*(pairPrice D hρ t p w m P J z s+weightRestError D w m P)

theorem singletonEnvelope_nonneg (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) {w : ℝ} (hw : 0<w)
    (m : ℕ) {P : ℝ} (hP : 0≤P) (J : ℝ) (z s : Option Level) :
    0 ≤ singletonEnvelope D hρ t p w m P J z s := by
  unfold singletonEnvelope
  exact mul_nonneg (by positivity) (add_nonneg (pairPrice_nonneg D hD hρ t p w m P J z s)
    (weightRestError_nonneg D hw m hP))

omit [Fintype O] in
theorem CompactRow.powerMoment_single_bound (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (H : (O → Configuration n) → ℝ) {C : ℝ} (hC : ∀ z, |H z|≤C) (i : ℕ) (T : CompactTree (Name O)) :
    Q.powerMoment μ H {i} (singlePower i 4) T≤C*Q.scalarRate^4 := by
  let S := (shapeOf T).1
  let q := mapClocks id S (CompactShape.clip 0 S (shapeOf T).2)
  let P := spinLaw Q.physicalModel μ Q.floor S q
  let F := powerObservable Q.alpha Q.center H {i} (singlePower i 4) S (shapeOf T).2
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  have h (z : Outcome (Configuration (n+1)) S) : ‖F z‖≤C*Q.scalarRate^4 := by
    simpa only [Finset.prod_singleton,singlePower,ite_true] using Q.powerObs_bound H hC {i} (singlePower i 4) S (shapeOf T).2 z
  change (∫ z,F z ∂P)≤_
  refine ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans ?_
  have hN := norm_integral_le_of_norm_le_const (μ := P) (.of_forall h)
  rwa [probReal_univ,mul_one] at hN

private theorem ofTrial_free_right (q : Level) :
    (CompactWeights.ofFree D.s (freeMeasure D)).right q∈Icc (0:ℝ) 1 := by
  change D.s+(freeMeasure D).real (Iic q)∈Icc (0:ℝ) 1
  refine ⟨add_nonneg D.floorRange.1.le measureReal_nonneg,?_⟩
  have hm : (freeMeasure D).real univ=1-D.s := by
    unfold freeMeasure
    rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have h := measureReal_mono (μ := freeMeasure D) (subset_univ (Iic q)) (measure_ne_top _ _)
  rw [hm] at h
  linarith

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in

theorem trialSingleton_birth_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t p : Level} (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hTlevels : T.forkNodes⊆({t,p}:Finset Level))
    (hFt : t∈freeSupport D) (hFp : p∈freeSupport D)
    (i : ℕ) {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ v∈({t,p}:Finset Level), replicaMoment D v 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    let H := localOldRestPower Q t w m a b
    let E := singletonEnvelope D hρ.1 t p w m P J
    (∀ z, Integrable (fun s => E z (some s)) (freeMeasure D)) →
    Integrable (fun z => price (freeMeasure D) (E (some z))) (freeMeasure D) →
    Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) H {i} (singlePower i 4) T ≤
      (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2)*price (freeMeasure D) (fun z => price (freeMeasure D) (E z)) := by
  intro Q H E hI hJ'
  let ν := freeMeasure D
  let W := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure W.free := inferInstanceAs (IsFiniteMeasure ν)
  let f := Q.powerMoment D.profile.val H {i} (singlePower i 4)
  let C := ∑ z : O → Configuration n, |H z|
  have hC (z : O → Configuration n) : |H z|≤C := Finset.single_le_sum (fun x _ => abs_nonneg (H x)) (Finset.mem_univ z)
  have hC₀ : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF : ∀ U, 0≤f U := Q.powerMoment_nonneg _ H (fun _ => by unfold H localOldRestPower; positivity) _ _
  have hP₀ : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  have hD : 2≤D.N := by rw [hN]; omega
  have hLeft := CompactWeights.ofFree_agree D.s ν hν
  have hRight : ∀ q, W.right q∈Icc (0:ℝ) 1 := ofTrial_free_right D
  have hsupp : ∀ᵐ q ∂W.free, q∈freeSupport D := Measure.support_mem_ae (μ := ν)
  have HBound (q : Option Level) (U : CompactTree (Name O)) (_ : ChoiceResult (mark i false) 0 T q U)
      (s : Option Level) (V : CompactTree (Name O)) (_ : ChoiceResult (mark i true) 0 U s V) :
      f V≤C*Q.scalarRate^4 := CompactRow.powerMoment_single_bound Q _ H hC i V
  have hPoint (q : Option Level) (U : CompactTree (Name O)) (hU : ChoiceResult (mark i false) 0 T q U)
      (s : Option Level) (V : CompactTree (Name O)) (hV : ChoiceResult (mark i true) 0 U s V)
      (hq : fits (freeSupport D) q) (hs : fits (freeSupport D) s) : f V≤E q s :=
    inserted_singleton_price D hn hN hρ clock hν hT ho hab hO ht hTlevels hFt hFp hq hs hU hV hw m hP hJ
  change T.variation W (tags marks {i}) f≤_
  rw [variation_eq_runPositive W hLeft,show tags (marks (O := O)) ({i}:Labels) = [mark i false,mark i true] by simp [tags,marks]]
  exact choosePositive_pair_price_ae W hRight _ _ 0 T ho hLive f hF (mul_nonneg hC₀ (by positivity)) E
    (singletonEnvelope_nonneg D hD hρ.1 t p hw m hP₀ J) hI hJ' (freeSupport D) hsupp HBound hPoint

end
end SKSharp.Heat.Spine
