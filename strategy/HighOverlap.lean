module
public import ReplicaTail
public import ReplicaMean
public import TailDecay
public import Oscillation

@[expose] public section

open QuantitativePaper QuantitativeFollowup Filter Set SKUpper
namespace SKSharp
noncomputable section

open TwoCopy

theorem highOverlap {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b → ∀ (μ : Paper.ParisiMeasure) (q : Paper.Overlap),
        let r := radius n
        let a := (r^4/b^10)/β
        let t : ℝ := 1-r^2
        let ht : t ≤ 1 := sub_le_self _ (sq_nonneg _)
        (vectorConditionalReplicaLaw (n:=n) μ β t a ht q).real
          {z | J.q+K*Real.sqrt r ≤ QuantitativePaper.overlap n z.2.1 z.2.2} ≤ r^d := by
  obtain ⟨K,hK,h⟩ := splitTail hβ J
  refine ⟨K,hK,?_⟩
  intro d
  filter_upwards [eventually_ge_atTop (2:ℕ),tailDecay β d,
    smallRadius.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn hd hs
  intro b hb μ q
  dsimp only
  rw [replicaTail_eq]
  exact (h n hn hs.le b hb μ q).trans hd

theorem trialUpperMean {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b →
        ∀ D : Trial, D.N = n → D.β = β → D.ρ = radius n^2 →
          D.s = (radius n^4/b^10)/β → ∀ q : Level,
            expectedSelfOverlap D q ≤ J.q+C*Real.sqrt (radius n) := by
  obtain ⟨K,hK,h⟩ := highOverlap hβ J
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [h 1, eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro b hb D hN hB hρ hs q
  subst n
  subst β
  have hr := radius_pos hn'
  have hr' : radius D.N ≤ Real.sqrt (radius D.N) :=
    Real.le_sqrt_of_sq_le (pow_le_of_le_one hr.le (radius_le hn') (by norm_num))
  have ht : oldTime D < 1 := by
    unfold oldTime
    rw [hρ]
    exact sub_lt_self _ (by positivity)
  have hu : 0 ≤ J.q + K*Real.sqrt (radius D.N) :=
    add_nonneg J.top.1.le (by positivity)
  refine (mean_le_cutoff_add_tail D.positiveSize D.profile.val D.β (oldTime D) D.s
    D.positiveBeta.ne' ht q hu).trans ?_
  have hcut := hn b hb D.profile.val q
  dsimp only at hcut
  rw [pow_one] at hcut
  have he : 1-radius D.N^2 = oldTime D := by unfold oldTime; rw [hρ]
  rw [← hs] at hcut
  have hsub : (vectorConditionalReplicaLaw (n := D.N) D.profile.val D.β (oldTime D) D.s
      ht.le q).real {z | J.q+K*Real.sqrt (radius D.N) ≤
      QuantitativePaper.overlap D.N z.2.1 z.2.2} ≤ radius D.N := by
    convert hcut using 3
    exact he.symm
  linarith only [hsub,hr']

end
end SKSharp
