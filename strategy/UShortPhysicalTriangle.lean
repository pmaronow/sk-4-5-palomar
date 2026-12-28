module
public import UShortFullRank
public import UShortTriangleCovariance

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def physicalTriangle {T : Type*} (t x : T → Level) : Set (T×Level) :=
  {p | t p.1 < p.2 ∧ p.2 < x p.1}

theorem cutTriangle_measurable {T : Type*} [MeasurableSpace T] {t x : T → ℝ}
    (ht : Measurable t) (hx : Measurable x) : MeasurableSet (cutTriangle t x) :=
  (measurableSet_le (ht.comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd (hx.comp measurable_fst))

theorem fullFreeRank_unit (D : Trial) (hzero : cdf D 0 = D.s) (q : Level) :
    fullFreeRank D q ∈ Icc (0:ℝ) 1 := by
  have h₁ := Paper.parisiCDF_monotone D.profile.val q.prop.1
  have h₂ := Paper.parisiCDF_le_one D.profile.val q
  change cdf D 0 ≤ cdf D q at h₁
  change cdf D q ≤ 1 at h₂
  unfold fullFreeRank
  exact ⟨sub_nonneg.mpr (hzero ▸ h₁),
    (sub_le_self _ D.floorRange.1.le).trans h₂⟩

set_option maxHeartbeats 1300000 in
theorem physical_triangle_rank {T : Type*} [MeasurableSpace T] (D : Trial)
    (hzero : cdf D 0 = D.s) (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    {f : T×Level → ℝ} (hf : Measurable f) :
    (∫ p in physicalTriangle t x,f p ∂χ.prod η) =
      ∫ p in cutTriangle (fullFreeRank D ∘ t) (fullFreeRank D ∘ x),
        f (p.1,freeQuantile D p.2) ∂χ.prod (η.map (fullFreeRank D)) := by
  let R := fullFreeRank D
  let Q := freeQuantile D
  let a := R ∘ t
  let b := R ∘ x
  have hR : Measurable R := fullFreeRank_measurable D
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  let τ : T×Level → T×ℝ := Prod.map id R
  let ψ : T×ℝ → T×Level := Prod.map id Q
  have hτ : Measurable τ := measurable_id.prodMap hR
  have hψ : Measurable ψ := measurable_id.prodMap hQ
  have hMap : χ.prod (η.map R) = (χ.prod η).map τ := by
    simpa only [Measure.map_id] using Measure.map_prod_map χ η measurable_id hR
  have hCut : MeasurableSet (cutTriangle a b) := cutTriangle_measurable (hR.comp ht) (hR.comp hx)
  have hInv : ∀ᵐ p : T×Level ∂χ.prod η, Q (R p.2) = p.2 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (s:={p | Q (R p.2) = p.2})
      (measurableSet_eq_fun (hQ.comp (hR.comp measurable_snd)) measurable_snd)).mpr
    exact .of_forall fun _ => (freeQuantile_fullFreeRank_ae D hzero hcont).filter_mono (ae_mono hη)
  have hSep (u : T → Level) (hu : Measurable u) :
      ∀ᵐ p : T×Level ∂χ.prod η, R p.2 ≠ R (u p.1) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (s:={p | R p.2 ≠ R (u p.1)})
      (measurableSet_eq_fun (hR.comp measurable_snd) (hR.comp (hu.comp measurable_fst))).compl).mpr
    exact .of_forall fun z => fullFreeRank_avoids D hzero hcont hη (R (u z))
  have hEq : physicalTriangle t x =ᵐ[χ.prod η] τ ⁻¹' cutTriangle a b := by
    filter_upwards [hSep t ht,hSep x hx] with p hFirst hLast
    change (t p.1 < p.2 ∧ p.2 < x p.1) = (R (t p.1) ≤ R p.2 ∧ R p.2 < R (x p.1))
    have hMo := fullFreeRank_mono D
    apply propext
    exact ⟨fun hp => ⟨hMo hp.1.le,(hMo hp.2.le).lt_of_ne hLast⟩,
      fun hp => ⟨lt_of_not_ge fun hb => hFirst ((hMo hb).antisymm hp.1),
        lt_of_not_ge fun hb => (hMo hb).not_gt hp.2⟩⟩
  change (∫ p in physicalTriangle t x, f p ∂χ.prod η) =
    ∫ p in cutTriangle a b,(f ∘ ψ) p ∂χ.prod (η.map R)
  rw [hMap,setIntegral_map hCut (hf.comp hψ).aestronglyMeasurable hτ.aemeasurable]
  rw [setIntegral_congr_set hEq]
  apply integral_congr_ae
  filter_upwards [hInv.filter_mono (ae_mono Measure.restrict_le_self)] with p hp
  change f p = f (p.1,Q (R p.2))
  rw [hp]

theorem physical_triangle_scope {T : Type*} [MeasurableSpace T] (D : Trial)
    (hzero : cdf D 0 = D.s) {χ : Measure T} {t x : T → Level} {R : ℝ}
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ R) :
    ∀ᵐ z ∂χ, z ∈ cutScope R 1 (fullFreeRank D ∘ t) (fullFreeRank D ∘ x) := by
  filter_upwards [hSpan] with z hz
  have hu := fullFreeRank_unit D hzero (t z)
  refine ⟨hu.1,hu.2,fullFreeRank_mono D hz.1,?_⟩
  change cdf D (x z)-D.s ≤ cdf D (t z)-D.s+R
  linarith only [hz.2]

end
end SKSharp.UpperFlank
