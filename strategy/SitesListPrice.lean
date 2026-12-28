module
public import WeakClock
public import SitesChoiceAffine
public import HeatRankThermal
public import SitesListSingleton

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree ChoiceChart MarkedNames Cavity SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

variable {ι : Type*} [Fintype ι]
omit [Fintype O] in
private theorem singleBound (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (H : (O → Configuration n) → ℝ) {C : ℝ} (hC : ∀ z, |H z|≤C) (i k : ℕ) (T : CompactTree (Name O)) :
    Q.powerMoment μ H {i} (singlePower i k) T≤C*Q.scalarRate^k := by
  let S := (shapeOf T).1
  let q := mapClocks id S (CompactShape.clip 0 S (shapeOf T).2)
  let P := spinLaw Q.physicalModel μ Q.floor S q
  let F := powerObservable Q.alpha Q.center H {i} (singlePower i k) S (shapeOf T).2
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  have h (z : Outcome (Configuration (n+1)) S) : ‖F z‖≤C*Q.scalarRate^k := by
    simpa only [Finset.prod_singleton,singlePower,ite_true] using Q.powerObs_bound H hC {i} (singlePower i k) S (shapeOf T).2 z
  change (∫ z,F z ∂P)≤_
  refine ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans ?_
  have hN := norm_integral_le_of_norm_le_const (μ := P) (.of_forall h)
  rwa [probReal_univ,mul_one] at hN

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem listSingleton_affine (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t : Level} {cuts : ι → Level} (i₀ : ι) (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hTlevels : ∀ p ∈ T.forkNodes, p∈range cuts)
    (he : cuts i₀=t) (hE : ∀ j, cuts j ∈ freeSupport D)
    (i : ℕ) {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ j, replicaMoment D (cuts j) 1 8≤J)
    (k : ℕ) {d e : ℝ} (hd : 0≤d) (he₀ : 0≤e)
    (hScale : let Q := ofTrial D hn hρ clock
      let H := localOldRestPower Q t w m a b
      ∀ V : CompactTree (Name O), V.orderedForks → V.labels = (active (O := O) {i}).val →
        (∀ q ∈ V.forkNodes, q ∈ freeSupport D) →
        Q.powerMoment D.profile.val H {i} (singlePower i k) V ≤
          d * Q.powerMoment D.profile.val H {i} (singlePower i 4) V + e) :
    let Q := ofTrial D hn hρ clock
    let H := localOldRestPower Q t w m a b
    Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) H {i} (singlePower i k) T ≤
      (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2)*
        (d*(∑ j, singletonPaid D hρ.1 t (cuts j) w m P J)+e*(1+(freeMeasure D).real univ)^2) := by
  intro Q H
  let f₀ (j : ι) := singletonEnvelope D hρ.1 t (cuts j) w m P J
  let E (z s : Option Level) := ∑ j, f₀ j z s
  let ν := freeMeasure D
  let W := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure W.free := inferInstanceAs (IsFiniteMeasure ν)
  let f := Q.powerMoment D.profile.val H {i} (singlePower i k)
  let C := ∑ z : O → Configuration n, |H z|
  have hC (z : O → Configuration n) : |H z|≤C := Finset.single_le_sum (fun x _ => abs_nonneg (H x)) (Finset.mem_univ z)
  have hC₀ : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF : ∀ U, 0≤f U := Q.powerMoment_nonneg _ H (fun _ => by unfold H localOldRestPower; positivity) _ _
  have hP₀ : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  have hD : 2≤D.N := by rw [hN]; omega
  obtain ⟨hI,hJ',hTot⟩ := price_sum_data (freeMeasure D) f₀
    (fun j => singletonPaid D hρ.1 t (cuts j) w m P J)
    (fun j => singletonEnvelope_price_data D hD hρ.1 t (cuts j) w m P J)
  have hPos (j : ι) := singletonEnvelope_nonneg D hD hρ.1 t (cuts j) hw m hP₀ J
  have hLeft := CompactWeights.ofFree_agree D.s ν hν
  have hRight : ∀ q, W.right q∈Icc (0:ℝ) 1 := Sites.trialFree_right_range D
  have hsupp : ∀ᵐ q ∂W.free, q∈freeSupport D := Measure.support_mem_ae (μ := ν)
  have HBound (q : Option Level) (U : CompactTree (Name O)) (_ : ChoiceResult (mark i false) 0 T q U)
      (s : Option Level) (V : CompactTree (Name O)) (_ : ChoiceResult (mark i true) 0 U s V) :
      f V≤C*Q.scalarRate^k := singleBound Q _ H hC i k V
  have hPoint (q : Option Level) (U : CompactTree (Name O)) (hU : ChoiceResult (mark i false) 0 T q U)
      (s : Option Level) (V : CompactTree (Name O)) (hV : ChoiceResult (mark i true) 0 U s V)
      (hq : fits (freeSupport D) q) (hs : fits (freeSupport D) s) : f V≤d*E q s+e := by
    obtain ⟨j,hj⟩ := inserted_singleton_choice D hn hN hρ clock hν hT ho hab hO i₀ ht hTlevels he hE hq hs hU hV hw m hP hJ
    have hL : V.forkNodes ⊆ (T.forkNodes ∪ addedLevels q ∪ addedLevels s) :=
      hV.levels.trans (Finset.union_subset_union hU.levels le_rfl)
    have hSupp (v : Level) (hv : v∈V.forkNodes) : v ∈ freeSupport D := by
      rcases Or.imp_left (hTlevels v) (fork_options (hL hv)) with ⟨j',hj'⟩ | h | h
      · exact hj' ▸ hE j'
      · cases q with
        | none => simp at h
        | some q => exact (Option.mem_some.mp h) ▸ hq
      · cases s with
        | none => simp at h
        | some s => exact (Option.mem_some.mp h) ▸ hs
    have hs' := hScale V hV.ordered (ChoiceResult.empty_to_singleLabels hT hU hV).2 hSupp
    exact hs'.trans (add_le_add (mul_le_mul_of_nonneg_left
      (hj.trans (Finset.single_le_sum (fun j' _ => hPos j' q s) (Finset.mem_univ j))) hd) le_rfl)
  obtain ⟨hI₀,hI₁,hPrice⟩ := Sites.price_affine_data ν E d e hI hJ'
  rw [← hTot,← hPrice]
  change T.variation W (tags marks {i}) f≤_
  rw [variation_eq_runPositive W hLeft,show tags (marks (O := O)) ({i}:Labels) = [mark i false,mark i true] by simp [tags,marks]]
  exact choosePositive_pair_price_ae W hRight _ _ 0 T ho hLive f hF (mul_nonneg hC₀ (pow_nonneg Q.scalarRate_pos.le _))
    (fun z s => d*E z s+e)
    (fun z s => add_nonneg (mul_nonneg hd (Finset.sum_nonneg fun j _ => hPos j z s)) he₀) hI₀ hI₁ (freeSupport D) hsupp HBound hPoint

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem listSingleton_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t : Level} {cuts : ι → Level} (i₀ : ι) (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hTlevels : ∀ p ∈ T.forkNodes, p∈range cuts)
    (he : cuts i₀=t) (hE : ∀ j, cuts j ∈ freeSupport D)
    (i : ℕ) {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ j, replicaMoment D (cuts j) 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    let H := localOldRestPower Q t w m a b
    Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) H {i} (singlePower i 4) T ≤
      (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2)*∑ j, singletonPaid D hρ.1 t (cuts j) w m P J := by
  have h := listSingleton_affine D hn hN hρ clock hν T hT ho hLive hab hO i₀ ht hTlevels he hE
    i hw m hP hJ 4 zero_le_one (le_refl (0:ℝ)) (by simp)
  simpa only [one_mul,zero_mul,add_zero] using h

end
end SKSharp.Heat.Spine
