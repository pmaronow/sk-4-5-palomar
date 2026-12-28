module
public import UShortRankSection
public import UShortTrianglePrice

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1350000 in
theorem physical_triangle_covariance_price {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    (D : Trial) (hzero : cdf D 0 = D.s) (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) (P : Measure Ω)
    [IsFiniteMeasure χ] [IsFiniteMeasure η] [IsFiniteMeasure P] (hη : η ≤ freeMeasure D)
    {F : T → Ω → ℝ} {G : Level → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G))
    {U V : ℝ} (hU : 0 ≤ U) (hF' : ∀ z sample, |F z sample| ≤ U) (hG' : ∀ y sample, |G y sample| ≤ V)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ R) (J : ℕ)
    {A₀ B₀ C₀ D₀ G₀ : ℝ} (hC₀ : 0 ≤ C₀) {g : Level → ℝ}
    (hg : Measurable g) (hg₀ : ∀ q, 0 ≤ g q) (hgB : ∀ q, g q ≤ G₀)
    (hCov : ∀ p, |cutCovKernel P F G p| ≤ C₀*g p.2) (hD₀ : (∫ q,g q^2 ∂η) ≤ D₀)
    (hList : let N := cellIndex R 1+1
      ∀ {w : T → ℝ}, Measurable w → (∀ z, |w z| ≤ 1) → ∀ {u : T → Level}, (u = t ∨ u = x) →
        ∀ n : Fin J, (∑ a : Fin N×Fin (2^n.val),
          ∫ sample,(∫ z in cutListRect R (fullFreeRank D ∘ t) (fullFreeRank D ∘ u)
            n a.1 a.2,w z*F z sample ∂χ)^2 ∂P) ≤ A₀)
    (hLevel : let N := cellIndex R 1+1
      ∀ n : Fin J, (∑ a : Fin N×Fin (2^n.val),
        ∫ sample,(∫ y in (fullFreeRank D) ⁻¹' cutLevelRect R n a.1 a.2,G y sample ∂η)^2 ∂P) ≤ B₀) :
    (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel P F G (z,y) ∂η| ∂χ) ≤
      2*((J:ℝ)*(Real.sqrt A₀*Real.sqrt B₀)+
        C₀*Real.sqrt (cutMesh (2*R) J*χ.real univ)*Real.sqrt ((2*K*R)*D₀)) := by
  let ν := η.map (fullFreeRank D)
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map η (fullFreeRank D)
  let a := fullFreeRank D ∘ t
  let b := fullFreeRank D ∘ x
  let Q := freeQuantile D
  let G' := G ∘ Q
  let g' := g ∘ Q
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hFR := fullFreeRank_measurable D
  have hGm : Measurable (Function.uncurry G') := hG.comp (hQ.prodMap measurable_id)
  have hg' : Measurable g' := hg.comp hQ
  have hχ' : χ.map a ≤ ENNReal.ofReal K • volume := by
    unfold a
    rw [← Measure.map_map hFR ht]
    have h := Measure.map_mono hχ hFR
    rw [Measure.map_smul _ hFR.aemeasurable,fullFreeRank_push D hzero hcont] at h
    exact h.trans (smul_le_smul_left _ Measure.restrict_le_self)
  have hν : ν ≤ ENNReal.ofReal (1:ℝ) • volume := by
    rw [ENNReal.ofReal_one,one_smul]
    exact fullFreeRank_submeasure D hzero hcont hη
  have hGRead (sample : Ω) {S : Set ℝ} (hS : MeasurableSet S) :
      (∫ y in S,G' y sample ∂ν) = ∫ q in (fullFreeRank D) ⁻¹' S,G q sample ∂η :=
    rank_column_integral D hzero hcont hη (hG.comp (measurable_id.prodMk measurable_const)) hS
  have hgRead : (∫ y,g' y^2 ∂ν) = ∫ q,g q^2 ∂η := by
    have h := rank_column_integral D hzero hcont hη (hg.pow_const 2) MeasurableSet.univ
    change (∫ y,g (freeQuantile D y)^2 ∂η.map (fullFreeRank D)) = _
    simpa only [setIntegral_univ,preimage_univ] using h
  have hS := physical_triangle_scope D hzero hSpan
  have hCut := physical_triangle_L1_rank D hzero hcont χ η hη t x (cutCovKernel_measurable P hF hG)
  rw [hCut]
  have hRows : let N := cellIndex R 1+1
      ∀ {w : T → ℝ}, Measurable w → (∀ z, |w z| ≤ 1) → ∀ {u : T → ℝ}, (u = a ∨ u = b) →
        ∀ n : Fin J, (∑ ij : Fin N×Fin (2^n.val),
          ∫ sample,(∫ z in cutListRect R a u n ij.1 ij.2,w z*F z sample ∂χ)^2 ∂P) ≤ A₀ := by
    dsimp only
    intro w hw hW u hu n
    rcases hu with rfl|rfl
    · exact hList hw hW (Or.inl rfl) n
    · exact hList hw hW (Or.inr rfl) n
  have hCols : let N := cellIndex R 1+1
      ∀ n : Fin J, (∑ ij : Fin N×Fin (2^n.val),
        ∫ sample,(∫ y in cutLevelRect R n ij.1 ij.2,G' y sample ∂ν)^2 ∂P) ≤ B₀ := by
    dsimp only
    intro n
    have he (ij : Fin (cellIndex R 1+1)×Fin (2^n.val)) (sample : Ω) :=
      hGRead sample (S:=cutLevelRect R n.val ij.1 ij.2) measurableSet_Ico
    simp_rw [he]
    exact hLevel n
  have h := rank_triangle_covariance_price χ ν P hF hGm hU hF' (fun p sample => hG' (Q p) sample)
    hR hK (by norm_num : (0:ℝ) ≤ 1) (hFR.comp ht) (hFR.comp hx) hχ' hν hS J hC₀ hg'
    (fun p => hg₀ (Q p)) (fun p => hgB (Q p)) (fun p => hCov (p.1,Q p.2))
    (hgRead.trans_le hD₀) hRows hCols
  change (∫ z,|∫ y in Ico (a z) (b z),cutCovKernel P F G' (z,y) ∂ν| ∂χ) ≤ _
  simpa only [one_mul] using h

end
end SKSharp.UpperFlank
