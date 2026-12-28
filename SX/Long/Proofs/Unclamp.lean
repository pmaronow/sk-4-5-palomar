module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper SKSharp.Long

private theorem ae_prod_of_ae_sections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] {f g : X → Y → ℝ}
    (h : ∀ᵐ x ∂μ, ∀ y, f x y = g x y) :
    ∀ᵐ p ∂(μ.prod ν), f p.1 p.2 = g p.1 p.2 := by
  have hnull : (μ.prod ν) ({x | ¬ ∀ y, f x y = g x y} ×ˢ (univ : Set Y)) = 0 := by
    rw [Measure.prod_prod, ae_iff.1 h, zero_mul]
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro p hp
  have hp' : ¬ f p.1 p.2 = g p.1 p.2 := hp
  exact Set.mem_prod.2 ⟨fun hall => hp' (hall p.2), Set.mem_univ _⟩

private theorem interval_eq_of_sections {D : Trial} {P U : Field D} {b : Bool}
    {l u : LongList → Level} {z : LongList}
    (hz : ∀ y, Hfun D P b z y = Hfun D U b z y) :
    interval D P b l u z = interval D U b l u z := by
  unfold interval
  simp only [hz]

public theorem Unclamp : SKSharp.Long.UnclampStatement := by
  unfold UnclampStatement
  intro D χ _ t L P U b l u h hU
  unfold IntervalData at hU ⊢
  obtain ⟨hUint, hUI, hUbd⟩ := hU
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hprod : ∀ᵐ p ∂(χ.prod (freeMeasure D)), Hfun D P b p.1 p.2 = Hfun D U b p.1 p.2 :=
    ae_prod_of_ae_sections χ (freeMeasure D) h
  have hI : interval D P b l u =ᵐ[χ] interval D U b l u :=
    h.mono fun z hz => interval_eq_of_sections hz
  have hIvol : (fun z => |interval D P b l u z|) =ᵐ[χ] (fun z => |interval D U b l u z|) :=
    hI.mono fun z hz => by simp only [hz]
  refine ⟨?_, ?_, ?_⟩
  · exact hUint.congr (hprod.mono fun p hp => hp.symm)
  · exact hUI.congr hI.symm
  · have heq : (∫ z, |interval D P b l u z| ∂χ) = ∫ z, |interval D U b l u z| ∂χ :=
      integral_congr_ae hIvol
    rw [heq]
    exact hUbd

end SKSharp.Long.Proofs
