module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
public import SKUpper.Assemblies.III.TaylorFourthNativeCellsV2

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace SKUpper.Route.MarkedHeat.CubicRestoration

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def restorationCharge (D : Trial) (z : Level) : ℝ :=
  momentPower D z .overlap 4 + (D.N : ℝ)⁻¹ ^ 4

private theorem moment_nonneg (D : Trial) (z : Level) : 0 ≤ momentPower D z .overlap 4 :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

private theorem charge_pos (D : Trial) (z : Level) : 0 < restorationCharge D z :=
  add_pos_of_nonneg_of_pos (moment_nonneg D z) (by positivity [D.positiveSize])

private theorem center_at_root_or_supported (D : Trial) (z : Level)
    (hz : z = 0 ∨ z ∈ freeSupport D) (h1 : z ≠ 1) :
    extendedMean D z = expectedSelfOverlap D z := by
  have anchor : (z : ℝ) ∈ clockAnchors D := by
    rcases hz with rfl | hs
    · simp [clockAnchors]
    · exact Or.inl ⟨z, hs, rfl⟩
  have h1' : (z : ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
  simp only [extendedMean, anchor, ite_true, anchorMean, h1', ite_false]
  by_cases h0 : (z : ℝ) = 0
  · rw [ite_eq_left h0, show z = 0 from Subtype.ext h0]
    exact (QuantitativeFollowup.vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).symm
  · rw [ite_eq_right h0, projIcc_of_mem _ z.property]

private theorem finite_arity_moment_bound (raw : RawPositiveComparisonV2Statement)
    (β : ℝ) (hβ : 1 < β) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
        ∀ (l : ℕ), 0 < l → l ≤ L → ∀ (H : HistoryTree l) (ζ : SourceParameters)
          (i j : Fin l), i ≠ j →
          let z := pairMeet H.original (i, j)
          extendedMean D z = expectedSelfOverlap D z →
          originalTestValue D ζ H.original
            (fun σ => |sourceDefect D z (σ i) (σ j)| ^ 4) ≤ C * restorationCharge D z := by
  classical
  choose C hC compare using fun n : Fin L =>
    raw.1.2 β hβ (n.val + 1) 4 (Nat.succ_pos _) (by decide)
  let bound := 1 + ∑ n, C n
  have sum_nonneg : 0 ≤ ∑ n, C n := Finset.sum_nonneg fun n _ => (hC n).le
  refine ⟨bound, by dsimp [bound]; linarith, ?_⟩
  intro D K trial hD domain l hl hL
  let n : Fin L := ⟨l - 1, by omega⟩
  have eq : l = n.val + 1 := by dsimp [n]; omega
  have stronger : C n ≤ bound := (Finset.single_le_sum (f := C)
    (fun j _ => (hC j).le) (Finset.mem_univ n)).trans (by dsimp [bound]; linarith)
  rw [eq]
  intro H ζ i j hij z hmean
  have hc := (compare n D K trial hD domain H i j 1 ζ (expectedSelfOverlap D z)).1
  have fullEq : originalTestValue D (sourceAxis (fun _ => 0) 1 1) H.original
      (fun σ => |sourceFullOverlap D 1 (σ i) (σ j) - expectedSelfOverlap D z| ^ 4) =
        momentPower D z .overlap 4 :=
    (sourceEndpoint_overlapMoment 4 raw.2 domain (Nat.succ_pos _) H.original i j hij 1).2
  rw [fullEq] at hc
  have rest : (fun σ : Fin (n.val + 1) → SourceSpin D => |sourceDefect D z (σ i) (σ j)| ^ 4) =
      fun σ => |sourceRestOverlap D (σ i) (σ j) - expectedSelfOverlap D z| ^ 4 := by
    funext σ
    simp only [sourceDefect, hmean]
  rw [rest]
  exact hc.trans (mul_le_mul_of_nonneg_right stronger (charge_pos D z).le)

theorem restoredFourDefects_price (raw : RawPositiveComparisonV2Statement)
    (norm : RawNormalizationStatement) (β : ℝ) (hβ : 1 < β) (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
        ∀ (m : ℕ) (l : Fin m → ℕ) (H : (k : Fin m) → HistoryTree (l k)),
          (∀ k, 0 < l k ∧ l k ≤ L) → ∀ (ζ : Fin m → SourceParameters)
          (factor : Fin 4 → Fin m) (i j : (a : Fin 4) → Fin (l (factor a))),
          (∀ a, i a ≠ j a) →
          let level := fun a => pairMeet (H (factor a)).original (i a, j a)
          (∀ a, (level a = 0 ∨ level a ∈ freeSupport D) ∧ level a ≠ 1) →
          let μ := fun k => rawLaw (twoProbeRow D (ζ k)) (H k).original.level (H k).original.tree
          let spin := fun k (y : TaylorSourceRecord D (H k).original) (b : Fin (l k)) =>
            spinAt ((H k).original.labels b) y.2
          let δ := fun a y => sourceDefect D (level a) (spin (factor a) y (i a)) (spin (factor a) y (j a))
          ∀ (F : ((k : Fin m) → TaylorSourceRecord D (H k).original) → ℝ) (B : ℝ), 0 ≤ B →
            (∀ᵐ x ∂Measure.pi μ, |F x| ≤ B) →
            |∫ x, F x * ∏ a, δ a (x (factor a)) ∂Measure.pi μ| ≤
              C * B * ∑ a, restorationCharge D (level a) := by
  obtain ⟨C, hC, bound⟩ := finite_arity_moment_bound raw β hβ L
  refine ⟨C / 4, by positivity, ?_⟩
  intro D K trial hD domain m l H arity ζ factor i j hij level hmean μ spin δ F B hB hF
  let _ (k : Fin m) : IsProbabilityMeasure (μ k) := by
    let G := (H k).original
    exact (norm D K trial domain.2.1 domain.2.2 (ζ k)).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hspin (k : Fin m) : Measurable (spin k) := Measurable.of_eval fun b =>
    (FourPapersCommon.measurable_observationLeafSpin _ _).comp measurable_snd
  have hint (a : Fin 4) : Integrable (fun y => |δ a y| ^ 4) (μ (factor a)) := by
    let P : SourceTest D (l (factor a)) := fun σ =>
      |sourceDefect D (level a) (σ (i a)) (σ (j a))| ^ 4
    exact (Integrable.of_finite : Integrable P ((μ (factor a)).map (spin (factor a)))).comp_measurable
      (hspin (factor a))
  refine (taylorFourthIndependentOccurrenceIntegralV2 μ factor δ F B hB hF hint).trans ?_
  calc
    _ ≤ (B / 4) * ∑ a, C * restorationCharge D (level a) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
      exact bound D K trial hD domain _ (arity (factor a)).1 (arity (factor a)).2
        (H (factor a)) (ζ (factor a)) (i a) (j a) (hij a)
          (center_at_root_or_supported D _ (hmean a).1 (hmean a).2)
    _ = _ := by rw [← Finset.mul_sum]; ring

end SKUpper.Route.MarkedHeat.CubicRestoration
