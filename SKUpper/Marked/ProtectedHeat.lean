module
public import SKUpper.Marked.GenealogyProtected
public import SKUpper.Marked.ComparisonJetCorner
public import SKUpper.Marked.HeatAssembly
public import SKUpper.Marked.ParameterIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Marked

abbrev ProtectedIndex := {z : Level × Level // 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1}

def protectedFactor (D : Trial) (Z : SourceTest D 4) (z : ProtectedIndex) (tie : Bool) : RawTreeTest D :=
  let T := if h : tie = true ∨ z.val.1 = z.val.2 then
    ProtectedGenealogy.tiedHistory ProtectedGenealogy.labels z.property.1 (z.property.2.1.trans_lt z.property.2.2)
  else ProtectedGenealogy.strictHistory ProtectedGenealogy.labels z.property.1
    (lt_of_le_of_ne z.property.2.1 (fun e => h (Or.inr e.symm))) z.property.2.2
  ⟨4,T,Z⟩

theorem protectedFactor_at_tie (D : Trial) (Z : SourceTest D 4) (z : ProtectedIndex)
    (hz : z.val.1 = z.val.2) : protectedFactor D Z z true = protectedFactor D Z z false := by
  simp [protectedFactor,hz]

def protectedJet {D : Trial} (A : SourceChoices D) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ)
    (ζ : SourceParameters) (moves : List (Fin 2)) (z : ProtectedIndex) :=
  w z * (sourceJet A ζ moves [protectedFactor D Z z true] - sourceJet A ζ moves [protectedFactor D Z z false])

theorem protectedJet_at_tie {D : Trial} (A : SourceChoices D) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ)
    (ζ : SourceParameters) (moves : List (Fin 2)) (z : ProtectedIndex) (hz : z.val.1 = z.val.2) :
    protectedJet A Z w ζ moves z = 0 := by
  simp [protectedJet, protectedFactor_at_tie D Z z hz]

private theorem derivative_at_section {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (slopes : SourceSlopesStatement) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ)
    (ζ : SourceParameters) (c : Fin 2) (moves : List (Fin 2)) (hm : moves.length ≤ 1)
    (z : ProtectedIndex) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun r => protectedJet A Z w (sourceAxis ζ c r) moves z)
      (protectedJet A Z w (sourceAxis ζ c t) (moves++[c]) z) (Icc 0 1) t := by
  have coord : ((sourceAxis ζ c t c : Level) : ℝ) = t := by simp [sourceAxis, sourceParameter, projIcc_of_mem _ ht]
  have update (r : ℝ) : sourceAxis (sourceAxis ζ c t) c r = sourceAxis ζ c r := by
    simp [sourceAxis, Function.update_idem]
  have h (tie : Bool) := slopes D K tag hD A hA [protectedFactor D Z z tie]
    (by intro X hx; simp only [List.mem_singleton] at hx; subst X; exact (by decide : 0 < 4)) moves (sourceAxis ζ c t) c hm
  simpa only [protectedJet,update,coord,Pi.sub_apply] using ((h true).sub (h false)).const_mul (w z)

private theorem jet_bound {D : Trial} (K : Constants D.β) (tag : TrialClass) (hD : sourceTestDomain D K tag)
    (norm : RawNormalizationStatement) (A : SourceChoices D) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ)
    (B : ℝ) (hB : 1 ≤ B) (hZ : ∀ σ, |Z σ| ≤ B) (ζ : SourceParameters) (moves : List (Fin 2))
    (z : ProtectedIndex) :
    |protectedJet A Z w ζ moves z| ≤ |w z| * (2 * sourceJetEnvelope D moves.length 4 B) := by
  have hp (k : ℕ) (H : HistoryTree k) := (norm D K tag hD.2.1 hD.2.2 ζ).2 H.original.depth
    H.original.level H.original.tree H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2
  have h (tie : Bool) := abs_sourceJet_le A ζ moves [protectedFactor D Z z tie] 4 B hB (by change 4+0 ≤ 4; decide)
    (by intro X hx; simp only [List.mem_singleton] at hx; subst X; exact ⟨(by decide : 0 < 4),hZ⟩) hp
  rw [protectedJet,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [h true,h false])) (abs_nonneg _)

theorem protectedIntegralSlope {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (normalize : RawNormalizationStatement) (slopes : SourceSlopesStatement)
    (π : Measure ProtectedIndex) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ) (hw : Integrable w π)
    (hm : ∀ ζ moves, moves.length ≤ 1 → AEStronglyMeasurable (protectedJet A Z w ζ moves) π)
    (ζ : SourceParameters) (c : Fin 2) (moves : List (Fin 2)) (hlen : moves.length ≤ 1) :
    HasDerivWithinAt (fun t => ∫ z, protectedJet A Z w (sourceAxis ζ c t) moves z ∂π)
      (∫ z, protectedJet A Z w ζ (moves++[c]) z ∂π) (Icc 0 1) (ζ c : ℝ) := by
  let B : ℝ := max 1 (∑ σ, |Z σ|)
  have hB : 1 ≤ B := le_max_left _ _
  have hZ (σ) : |Z σ| ≤ B := (Finset.single_le_sum (fun s _ => abs_nonneg (Z s))
    (Finset.mem_univ σ)).trans (le_max_right _ _)
  have hb := jet_bound K tag hD normalize A Z w B hB hZ
  have row (t) : Integrable (protectedJet A Z w (sourceAxis ζ c t) moves) π :=
    ((hw.abs).mul_const (2 * sourceJetEnvelope D moves.length 4 B)).mono' (hm _ _ hlen)
      (ae_of_all _ (fun z => hb _ _ z))
  have d := withinIntegral π (fun t => protectedJet A Z w (sourceAxis ζ c t) moves)
    (fun t => protectedJet A Z w (sourceAxis ζ c t) (moves++[c]))
    (fun z => |w z| * (2 * sourceJetEnvelope D (moves++[c]).length 4 B))
    (hw.abs.mul_const _) (fun t _ => row t)
    (ae_of_all _ (fun z t ht => ⟨derivative_at_section K tag hD A hA slopes Z w ζ c moves hlen z t ht,
      hb _ _ z⟩)) (ζ c : ℝ) (ζ c).property
  have same : sourceAxis ζ c (ζ c : ℝ) = ζ := by
    have hlevel : sourceParameter (ζ c : ℝ) = ζ c := projIcc_of_mem _ (ζ c).property
    simp [sourceAxis,hlevel]
  simpa only [same] using d

theorem protectedIntegralMixed {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (normalize : RawNormalizationStatement) (slopes : SourceSlopesStatement) (third : SourceThirdSlopesStatement)
    (π : Measure ProtectedIndex) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ) :
    (∫ z, protectedJet A Z w (squareParameters 0 0) [0,1] z ∂π) =
      ∫ z, protectedJet A Z w (squareParameters 0 0) [1,0] z ∂π := by
  have h := mixedSourceCorner slopes (cornerContinuity_of_sourceThirdSlopes normalize third) D K tag hD A hA
  apply integral_congr_ae
  filter_upwards with z
  have eqjet (tie : Bool) := h [protectedFactor D Z z tie]
    (by intro X hx; simp only [List.mem_singleton] at hx; subst X; exact (by decide : 0 < 4))
  simp only [protectedJet, eqjet]

end SKUpper.Marked
