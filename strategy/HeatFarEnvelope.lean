module
public import HeatFarMeasurable

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

variable (D : Trial)

def farEnvelope (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t p q s : Level) : ℝ :=
  pivotMoment D hρ w m j t q + cutMoment D hρ w m j t q t + cutMoment D hρ w m j t q p +
    cutMoment D hρ w m j t q q + cutMoment D hρ w m j t q s

theorem farEnvelope_nonneg (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t p q s : Level) :
    0≤farEnvelope D hρ w m j t p q s := by
  have h₀ := optionalMoment_nonneg D hN hρ w m j t q none
  have h₁ := optionalMoment_nonneg D hN hρ w m j t q (some t)
  have h₂ := optionalMoment_nonneg D hN hρ w m j t q (some p)
  have h₃ := optionalMoment_nonneg D hN hρ w m j t q (some q)
  have h₄ := optionalMoment_nonneg D hN hρ w m j t q (some s)
  dsimp only [optionalMoment,Option.elim] at h₀ h₁ h₂ h₃ h₄
  unfold farEnvelope
  positivity

theorem farEnvelope_bound (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t p q s : Level) :
    farEnvelope D hρ w m j t p q s≤5*((2/|w|)^m*(2:ℝ)^j) := by
  have h₀ := optionalMoment_bound D hN hρ w m j t q none
  have h₁ := optionalMoment_bound D hN hρ w m j t q (some t)
  have h₂ := optionalMoment_bound D hN hρ w m j t q (some p)
  have h₃ := optionalMoment_bound D hN hρ w m j t q (some q)
  have h₄ := optionalMoment_bound D hN hρ w m j t q (some s)
  dsimp only [optionalMoment,Option.elim] at h₀ h₁ h₂ h₃ h₄
  unfold farEnvelope
  linarith

theorem optionalMoment_le_farEnvelope (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t p q s : Level)
    (u : Option Level) (hu : ∀ v∈u,v=t ∨ v=p ∨ v=q ∨ v=s) :
    optionalMoment D hρ w m j t q u≤farEnvelope D hρ w m j t p q s := by
  have h₀ := optionalMoment_nonneg D hN hρ w m j t q none
  have h₁ := optionalMoment_nonneg D hN hρ w m j t q (some t)
  have h₂ := optionalMoment_nonneg D hN hρ w m j t q (some p)
  have h₃ := optionalMoment_nonneg D hN hρ w m j t q (some q)
  have h₄ := optionalMoment_nonneg D hN hρ w m j t q (some s)
  dsimp only [optionalMoment,Option.elim] at h₀ h₁ h₂ h₃ h₄
  unfold farEnvelope
  cases u with
  | none => dsimp only [optionalMoment,Option.elim]; linarith
  | some u =>
    rcases hu u (Option.mem_some_self u) with rfl|rfl|rfl|rfl <;>
      dsimp only [optionalMoment,Option.elim] <;> linarith

variable {Y : Type*} [MeasurableSpace Y]

theorem farEnvelope_measurable (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ)
    (t p q s : Y → Level) (ht : Measurable t) (hp : Measurable p) (hq : Measurable q) (hs : Measurable s) :
    Measurable (fun z => farEnvelope D hρ w m j (t z) (p z) (q z) (s z)) := by
  have h₀ := (pivotMoment_measurable D hρ w m j).comp (ht.prodMk hq)
  have hCut (u : Y → Level) (hu : Measurable u) :=
    (cutMoment_measurable D hρ w m j).comp (ht.prodMk (hq.prodMk hu))
  exact (((h₀.add (hCut t ht)).add (hCut p hp)).add (hCut q hq)).add (hCut s hs)

variable {χ : Measure Y} [IsFiniteMeasure χ]

private theorem cutMoment_majorant {t : Y → Level} {b : Budget} (d : b.Valid D χ t)
    {u : ℝ} (hu : 0<u) (q p : Level) (j : ℕ) (r : Y → Level)
    (hr : ∀ᵐ z ∂χ, Moving.eligible b (t z) p (r z)) :
    Majorant χ (fun z => cutMoment D d.localEstimates.ht b.w (b.j+1) j (t z) q (r z))
      (primary b u*(∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q)+secondary b u*(2:ℝ)^j) := by
  let G z := projectedLocal D (t z) b.w (b.j+1) (some (r z))
  refine (fixedPairPower_majorant d hu q p j G (hr.mono fun z hz => .inr ⟨r z,hz,.rfl⟩)).mono ?_
  exact .of_forall fun z => (cutMoment_integral D d.localEstimates.hN d.localEstimates.ht b.w (b.j+1) j (t z) q (r z)).le

theorem farEnvelope_majorant {t : Y → Level} {b : Budget} (d : b.Valid D χ t)
    {u : ℝ} (hu : 0<u) (hh : 0≤b.h) (q s : Level) (j : ℕ) (p : Y → Level)
    (hp : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z)) :
    Majorant χ (fun z => farEnvelope D d.localEstimates.ht b.w (b.j+1) j (t z) (p z) q s)
      (5*(primary b u*(∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q)+secondary b u*(2:ℝ)^j)) := by
  let G z := oneLeaf D (t z) b.w (b.j+1)
  let C := primary b u*(∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q)+secondary b u*(2:ℝ)^j
  have h₀ : Majorant χ (fun z => pivotMoment D d.localEstimates.ht b.w (b.j+1) j (t z) q) C := by
    refine (fixedPairPower_majorant d hu q 0 j G (.of_forall fun _ => .inl .rfl)).mono ?_
    exact .of_forall fun z => (pivotMoment_integral D d.localEstimates.ht b.w (b.j+1) j (t z) q).le
  have h₁ := cutMoment_majorant D d hu q 0 j t (.of_forall fun _ => eligible.self hh)
  have h₂ := cutMoment_majorant D d hu q 0 j p hp
  have h₃ := cutMoment_majorant D d hu q q j (fun _ => q) (.of_forall fun _ => .inl rfl)
  have h₄ := cutMoment_majorant D d hu q s j (fun _ => s) (.of_forall fun _ => .inl rfl)
  exact ((((h₀.add h₁).add h₂).add h₃).add h₄).enlarge (by change C+C+C+C+C≤5*C; ring_nf; exact le_rfl)

end
end SKSharp.Heat.Spine
