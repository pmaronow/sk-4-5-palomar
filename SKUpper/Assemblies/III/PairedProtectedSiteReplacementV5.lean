module
public import SKUpper.Assemblies.III.PairedProtectedClipCenterV5
public import SKUpper.Assemblies.III.TaylorOverlapTransport
import all SKUpper.Assemblies.III.ActiveRowSiteTransfer
import SKUpper.Assemblies.III.PhysicalSourceEndpointV3

@[expose] public section
noncomputable section

open MeasureTheory QuantitativePaper QuantitativeFollowup

namespace SKUpper

private theorem site_product_change {a b A B m n e f : ℝ}
    (ha : |a| ≤ m) (hB : |B| ≤ n) (hdA : |a - A| ≤ e) (hdB : |b - B| ≤ f) :
    |a*b - A*B| ≤ e*n + m*f := by
  rw [show a*b - A*B = (a-A)*B + a*(b-B) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hdA hB (abs_nonneg _) ((abs_nonneg _).trans hdA)
  · rw [abs_mul]
    exact mul_le_mul ha hdB (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem sourceRestOverlap_site_change (D : Trial) (hN : 2 ≤ D.N)
    (σ τ : SourceSpin D) :
    |sourceRestOverlap D σ τ - sourceFullOverlap D 1 σ τ| ≤ 2/(D.N : ℝ) := by
  let r := sourceRestOverlap D σ τ
  let s := sourceProbeFeature D 1 σ * sourceProbeFeature D 1 τ
  have hNpos : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hr : |r| ≤ 1 := abs_vectorOverlap_le_one (by omega : 0 < D.N - 1) _ _
  have hs : |s| = 1 := by simp [s, sourceProbeFeature, abs_mul]
  have hcast : ((D.N-1 : ℕ) : ℝ) = (D.N : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D.N), Nat.cast_one]
  have hdiff : r - (((D.N : ℝ)-1)*r+s)/(D.N : ℝ) = (r-s)/(D.N : ℝ) := by
    field_simp
    ring
  unfold sourceFullOverlap
  rw [hcast]
  change |r - (((D.N : ℝ)-1)*r+s)/(D.N : ℝ)| ≤ _
  rw [hdiff, abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right ((abs_sub r s).trans (by linarith)) hNpos.le

theorem protectedPacketRestCovariance_siteCostV5 {D : Trial} (hN : 2 ≤ D.N)
    {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 1))
      X.history.original.level X.history.original.tree))
    (meanFirst : extendedMean D (pairMeet X.history.original X.first) =
      expectedSelfOverlap D (pairMeet X.history.original X.first))
    (meanSecond : extendedMean D (pairMeet X.history.original X.second) =
      expectedSelfOverlap D (pairMeet X.history.original X.second)) :
    |restCovarianceAt X.history
        (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
        (appendRestMoment X false) 1 -
      restCovarianceAt X.history
        (fun σ => rawProtectedTest D q true (σ (X.original 2)) (σ (X.original 3)))
        (appendRestMoment X true) 1| ≤ 48/(D.N : ℝ) := by
  let G := X.history.original
  let ζ := sourceFace 0 1
  let n := (D.N : ℝ)
  let F : SourceTest D X.arity :=
    fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))
  let F' : SourceTest D X.arity :=
    fun σ => rawProtectedTest D q true (σ (X.original 2)) (σ (X.original 3))
  let U : SourceTest D X.arity := appendRestMoment X false
  let U' : SourceTest D X.arity := appendRestMoment X true
  have hNpos : 0 < n := by
    dsimp [n]
    exact_mod_cast D.positiveSize
  have hN₁ : (1 : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast D.positiveSize
  have hT : endpointWidth D.N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num)
  have hF (σ) : |F σ| ≤ 2 :=
    (rawProtectedTest_abs_le D q false _ _).trans (by linarith)
  have hF' (σ) : |F' σ| ≤ 2 :=
    (rawProtectedTest_abs_le D q true _ _).trans (by linarith)
  have hFd (σ) : |F σ - F' σ| ≤ 2/n := by
    dsimp only [F, F', rawProtectedTest, Bool.false_eq_true, ite_false, ite_true]
    rw [sub_sub_sub_cancel_right]
    refine (abs_clip_sub_clip _ _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact sourceRestOverlap_site_change D hN _ _
  let defect (full : Bool) (ab : Fin X.arity × Fin X.arity)
      (σ : Fin X.arity → SourceSpin D) :=
    restoredDefect D full (pairMeet G ab) (σ ab.1) (σ ab.2)
  have boundRest (ab : Fin X.arity × Fin X.arity)
      (hm : extendedMean D (pairMeet G ab) = expectedSelfOverlap D (pairMeet G ab))
      (σ : Fin X.arity → SourceSpin D) : |defect false ab σ| ≤ 2 := by
    dsimp only [defect, restoredDefect, Bool.false_eq_true, ite_false, sourceDefect]
    rw [hm]
    have hμ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) (pairMeet G ab)
    have hRest : |sourceRestOverlap D (σ ab.1) (σ ab.2)| ≤ 1 :=
      abs_vectorOverlap_le_one (by omega : 0 < D.N-1) _ _
    change 0 ≤ expectedSelfOverlap D (pairMeet G ab) ∧ expectedSelfOverlap D (pairMeet G ab) ≤ 1 at hμ
    have hMean : |expectedSelfOverlap D (pairMeet G ab)| ≤ 1 := abs_le.mpr
      ⟨(by linarith [hμ.1]), hμ.2⟩
    exact (abs_sub _ _).trans (by linarith)
  have boundFull (ab : Fin X.arity × Fin X.arity)
      (σ : Fin X.arity → SourceSpin D) : |defect true ab σ| ≤ 2 := by
    dsimp only [defect, restoredDefect, ite_true]
    rw [sourcePhysicalSpin_overlap_endpoint D hN]
    have hμ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) (pairMeet G ab)
    have hFull := abs_vectorOverlap_le_one D.positiveSize (sourcePhysicalSpin D 1 (σ ab.1))
      (sourcePhysicalSpin D 1 (σ ab.2))
    change 0 ≤ expectedSelfOverlap D (pairMeet G ab) ∧ expectedSelfOverlap D (pairMeet G ab) ≤ 1 at hμ
    have hMean : |expectedSelfOverlap D (pairMeet G ab)| ≤ 1 := abs_le.mpr
      ⟨(by linarith [hμ.1]), hμ.2⟩
    exact (abs_sub _ _).trans (by linarith)
  have boundChange (ab : Fin X.arity × Fin X.arity)
      (hm : extendedMean D (pairMeet G ab) = expectedSelfOverlap D (pairMeet G ab))
      (σ : Fin X.arity → SourceSpin D) : |defect false ab σ - defect true ab σ| ≤ 2/n := by
    simpa only [defect, restoredDefect, Bool.false_eq_true, ite_false, ite_true, sourceDefect, hm,
      sub_sub_sub_cancel_right] using sourceRestOverlap_site_change D hN (σ ab.1) (σ ab.2)
  have hU (σ) : |U σ| ≤ 4 := by
    change |defect false X.first σ * defect false X.second σ| ≤ _
    rw [abs_mul]
    calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul (boundRest X.first meanFirst σ)
        (boundRest X.second meanSecond σ) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hUd (σ) : |U σ - U' σ| ≤ 8/n := by
    change |defect false X.first σ * defect false X.second σ -
      defect true X.first σ * defect true X.second σ| ≤ _
    exact (site_product_change (boundRest X.first meanFirst σ) (boundFull X.second σ)
      (boundChange X.first meanFirst σ) (boundChange X.second meanSecond σ)).trans_eq (by ring)
  let E := originalTestValue D ζ G
  have valueSub (P Q : SourceTest D X.arity) : E (fun σ => P σ - Q σ) = E P - E Q :=
    integral_sub (testIntegrable G ζ P prob) (testIntegrable G ζ Q prob)
  have expectChange (P Q : SourceTest D X.arity) (c : ℝ) (h : ∀ σ, |P σ - Q σ| ≤ c) :
      |E P - E Q| ≤ c := by
    rw [← valueSub]
    exact abs_value_le G ζ _ prob c h
  have hJoint : |E (fun σ => F σ * U σ) - E (fun σ => F' σ * U' σ)| ≤ 24/n := by
    apply expectChange
    intro σ
    exact (site_product_change (hF σ) (show |U' σ| ≤ 4 by
      change |defect true X.first σ * defect true X.second σ| ≤ _
      rw [abs_mul]
      calc
        _ ≤ (2 : ℝ) * 2 := mul_le_mul (boundFull X.first σ) (boundFull X.second σ)
          (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num)
      (hFd σ) (hUd σ)).trans_eq (by ring)
  have hMeans : |E U * E F - E U' * E F'| ≤ 24/n := by
    exact (site_product_change (abs_value_le G ζ U prob 4 hU) (abs_value_le G ζ F' prob 2 hF')
      (expectChange U U' (8/n) hUd) (expectChange F F' (2/n) hFd)).trans_eq (by ring)
  change |(E (fun σ => F σ * U σ) - E F * E U) -
      (E (fun σ => F' σ * U' σ) - E F' * E U')| ≤ 48/n
  rw [show (E (fun σ => F σ * U σ) - E F * E U) -
    (E (fun σ => F' σ * U' σ) - E F' * E U') =
    (E (fun σ => F σ * U σ) - E (fun σ => F' σ * U' σ)) -
      (E U * E F - E U' * E F') by ring]
  exact ((abs_sub _ _).trans (add_le_add hJoint hMeans)).trans_eq (by ring)

theorem protectedPacketRestMoment_siteCostV5 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 1))
      X.history.original.level X.history.original.tree))
    (distinct : X.original 2 ≠ X.original 3)
    (meet : pairMeet X.history.original (X.original 2, X.original 3) = q)
    (meanFirst : extendedMean D (pairMeet X.history.original X.first) =
      expectedSelfOverlap D (pairMeet X.history.original X.first))
    (meanSecond : extendedMean D (pairMeet X.history.original X.second) =
      expectedSelfOverlap D (pairMeet X.history.original X.second)) :
    |restCovarianceAt X.history
        (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
        (appendRestMoment X false) 1 -
      physicalSourceMoment D X 2 3 (protectedValue q X)| ≤ 48/(D.N : ℝ) := by
  rw [← protectedPacketFullCovariance_eq_physicalV5 domain X q distinct meet]
  exact protectedPacketRestCovariance_siteCostV5 domain.2.1 X q prob meanFirst meanSecond

end SKUpper
