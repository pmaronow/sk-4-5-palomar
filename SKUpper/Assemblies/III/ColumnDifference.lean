module
public import SKUpper.Statements.III.PhysicalColumn

@[expose] public section
open MeasureTheory Set
open scoped BigOperators
namespace SKUpper

private theorem columnResponse_eq_parts (D : Trial) (p q : Level)
    (h : ∀ θ : Fin D.N → ℝ, columnCovariance D p q θ = columnStemCovariance D p q θ θ) :
    columnResponse D p q = columnCommonPart D p q + columnPrivatePart D p q := by
  have same : columnCovariance D p q = fun θ => columnStemCovariance D p q θ θ := funext h
  simp only [columnResponse, columnCommonPart, columnPrivatePart, fullColumnTrace,
    same]
  unfold columnDirection
  ring

private theorem signedIntegral_add_of_integrable {X : Type} [MeasurableSpace X]
    (Λ : SignedMeasure X) {f g : X → ℝ}
    (hf : Integrable f Λ.totalVariation) (hg : Integrable g Λ.totalVariation) :
    signedIntegral Λ (fun x => f x + g x) = signedIntegral Λ f + signedIntegral Λ g := by
  have hp : Λ.toJordanDecomposition.posPart ≤ Λ.totalVariation :=
    Measure.le_add_right le_rfl
  have hn : Λ.toJordanDecomposition.negPart ≤ Λ.totalVariation :=
    Measure.le_add_left le_rfl
  unfold signedIntegral
  rw [integral_add (hf.mono_measure hp) (hg.mono_measure hp),
    integral_add (hf.mono_measure hn) (hg.mono_measure hn)]
  ring

theorem columnDifference_of_deps : PhysicalColumnStatement → ColumnDifferenceStatement := by
  intro data β C₀ C₁ hβ hC₀ hC₁
  obtain ⟨_, _, _, _, protectedLaw, common, privateBound, _, _⟩ := data
  obtain ⟨A, a, hA, ha, N₁, common⟩ := common β C₀ C₁ hβ hC₀ hC₁
  obtain ⟨B, b, hB, hb, N₂, privateBound⟩ := privateBound β C₀ C₁ hβ hC₀ hC₁
  refine ⟨A + B, max a b, add_pos hA hB, ha.trans (le_max_left _ _), max N₁ N₂, ?_⟩
  intro D K tag hDeq hN hD j width Λ hΛ
  obtain ⟨hintA, hboundA⟩ :=
    common D K tag hDeq ((le_max_left _ _).trans hN) hD j width Λ hΛ
  obtain ⟨hintB, hboundB⟩ :=
    privateBound D K tag hDeq ((le_max_right _ _).trans hN) hD j width Λ hΛ
  have heq : columnDifferenceIntegrand (columnResponse D) =ᵐ[Λ.totalVariation]
      fun z => columnDifferenceIntegrand (columnCommonPart D) z +
        columnDifferenceIntegrand (columnPrivatePart D) z := by
    have hsupport := hΛ.2.2.2.2.1
    filter_upwards [hsupport] with z hz
    simp only [columnDifferenceIntegrand,
      columnResponse_eq_parts D z.2 z.2 (protectedLaw D K tag hD z.2 z.2 hz.2.1.2 hz.2.1.2 le_rfl),
      columnResponse_eq_parts D z.1 z.2 (protectedLaw D K tag hD z.1 z.2 hz.1.2 hz.2.1.2 hz.2.2.1)]
    ring
  refine ⟨(hintA.add hintB).congr heq.symm, ?_⟩
  have hp : Λ.toJordanDecomposition.posPart ≤ Λ.totalVariation :=
    Measure.le_add_right le_rfl
  have hn : Λ.toJordanDecomposition.negPart ≤ Λ.totalVariation :=
    Measure.le_add_left le_rfl
  have sint_eq : signedIntegral Λ (columnDifferenceIntegrand (columnResponse D)) =
      signedIntegral Λ (columnDifferenceIntegrand (columnCommonPart D)) +
        signedIntegral Λ (columnDifferenceIntegrand (columnPrivatePart D)) := by
    rw [← signedIntegral_add_of_integrable Λ hintA hintB]
    unfold signedIntegral
    rw [integral_congr_ae (ae_mono hp heq), integral_congr_ae (ae_mono hn heq)]
  have L : 1 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : 1 ≤ 2 + (D.N : ℝ))]
  let R := width / (clockMass D.N D.β D.ρ * bandValue D.s j)
  have hR : 0 ≤ R := by
    have hpref : 0 < A * logSize D.N ^ a :=
      mul_pos hA (Real.rpow_pos_of_pos (by linarith) _)
    exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hboundA) hpref
  rw [sint_eq]
  calc
    _ ≤ |signedIntegral Λ (columnDifferenceIntegrand (columnCommonPart D))| +
          |signedIntegral Λ (columnDifferenceIntegrand (columnPrivatePart D))| := by
            simpa [Real.norm_eq_abs] using norm_add_le
              (signedIntegral Λ (columnDifferenceIntegrand (columnCommonPart D)))
              (signedIntegral Λ (columnDifferenceIntegrand (columnPrivatePart D)))
    _ ≤ A * logSize D.N ^ a * R + B * logSize D.N ^ b * R := add_le_add hboundA hboundB
    _ ≤ A * logSize D.N ^ max a b * R + B * logSize D.N ^ max a b * R := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = (A + B) * logSize D.N ^ max a b * R := by ring

end SKUpper
