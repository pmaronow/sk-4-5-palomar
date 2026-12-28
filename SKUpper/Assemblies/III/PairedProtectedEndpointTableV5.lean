module
public import SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
public import SKUpper.Marked.ComparisonJetMass

@[expose] public section
noncomputable section

namespace SKUpper

private theorem abs_withinMoveIntegral_le {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (F : WithinMove H.vertices k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ u, |F u| ≤ M) :
    |withinMoveIntegral (D := D) H F| ≤ (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * M := by
  unfold withinMoveIntegral
  apply Marked.abs_rankedSourceEvaluation_le _ _ hk _ M hM <;> dsimp only
  · intro i j
    split_ifs with h
    · exact bound (.oldPair i j h)
    · simpa using hM
  · exact fun i a => bound (.oldFresh i a)
  · exact fun a b => bound (.separate a b)
  · exact fun a => bound (.same a)
  · exact fun a w => bound (.branch a w)
  · simpa using hM

theorem abs_protectedAppendIntegral_leV5 {D : Trial} (A : ConnectedAppends D 4)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ u v, |F u v| ≤ M) :
    |A.integral F| ≤ (73 * 157 : ℝ) * M := by
  unfold ConnectedAppends.integral
  have inner (u : A.FirstChoice) :
      |withinMoveIntegral (D := D) (u.apply A.first).after (F u)| ≤ 157 * M := by
    let B := u.apply A.first
    have hB₀ : 0 < B.arity := Nat.zero_lt_of_lt B.first.isLt
    have hB₆ : (B.arity : ℝ) ≤ 6 := by
      exact_mod_cast (Marked.addressedAppend_arity_bounds B).2
    have hB2 : (B.arity : ℝ)^2 ≤ 36 := by
      nlinarith only [hB₆, mul_nonneg
        (show 0 ≤ 6 - (B.arity : ℝ) by linarith) (show 0 ≤ 6 + (B.arity : ℝ) by positivity)]
    refine (abs_withinMoveIntegral_le B.after hB₀ (F u) M hM (bound u)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hB₆, hB2]) hM
  have h := abs_withinMoveIntegral_le (D := D) A.base (by decide) _ (157 * M)
    (by positivity) inner
  exact h.trans_eq (by ring)

theorem protectedRestQuadraticEndpoint_siteCostV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag) (meets : SameOriginalTerminalStatement)
    {p q : Level} (packet : protectedAppendsChoice D p q) {B : ℝ} (hB : 0 ≤ B)
    (δ : (u : packet.val.FirstChoice) → packet.val.SecondChoice u → ℝ)
    (hread :
      let A := packet.val
      A.integral (fun u v => let X := A.summand u v
        scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
          (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
          (appendRestMoment X false) 1) -
      A.integral (fun u v => let X := A.summand u v
        scalarSourceCumulant D X 0 1 * restCovarianceAt X.history
          (fun σ => rawProtectedTest D q true (σ (X.original 2)) (σ (X.original 3)))
          (appendRestMoment X true) 1) = A.integral δ)
    (bound : ∀ u v, |δ u v| ≤ B/(D.N : ℝ)) :
    |protectedPacketRestQuadraticV5 D q packet.val 1 - protectedQuadraticWith D q packet.val| ≤
      |sourcePrefactor D true| * ((73 * 157 : ℝ) * B) / (D.N : ℝ) := by
  rw [← protectedPacketFullQuadratic_eq_physicalV5 domain meets packet]
  unfold protectedPacketRestQuadraticV5 connectedQuadraticWith
  dsimp only at hread
  rw [← mul_sub, hread, abs_mul]
  have h := abs_protectedAppendIntegral_leV5 packet.val δ (B/(D.N : ℝ)) (by positivity) bound
  calc
    _ ≤ |sourcePrefactor D true| * ((73 * 157 : ℝ) * (B/(D.N : ℝ))) :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

end SKUpper
