module
public import HeatFarCandidates

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

omit [IsFiniteMeasure χ] in

theorem uniform_choice {I : Type} (P : Z → I → Prop) (F : Z → I → ℝ)
    (hp : ∀ z, ∃ i, P z i) (hf : ∀ z i, 0≤F z i)
    (hb : ∀ z, ∃ B, ∀ i, F z i≤B)
    {C : ℝ} (hc : ∀ a : Z → I, (∀ z, P z (a z)) → Majorant χ (fun z => F z (a z)) C) :
    ∃ g : Z → ℝ, Integrable g χ ∧ (∫ z, g z ∂χ)≤2*C ∧
      ∀ᵐ z ∂χ, 0≤g z ∧ ∀ i, P z i → F z i≤g z := by
  have ha (z : Z) : ∃ i, P z i ∧ ∀ j, P z j → F z j ≤ 2*F z i := by
    obtain ⟨i,hpi⟩ := hp z
    obtain ⟨B,hB⟩ := hb z
    let S := (F z) '' {j | P z j}
    have hS : BddAbove S := ⟨B,by rintro _ ⟨j,_,rfl⟩; exact hB j⟩
    have hs (j) (hj : P z j) : F z j ≤ sSup S := le_csSup hS ⟨j,hj,rfl⟩
    by_cases h : sSup S≤0
    · exact ⟨i,hpi,fun j hj => (hs j hj).trans (h.trans (mul_nonneg (by norm_num) (hf z i)))⟩
    obtain ⟨_,⟨j,hj,rfl⟩,hj'⟩ := exists_lt_of_lt_csSup
      (show S.Nonempty from ⟨_,i,hpi,rfl⟩) (show sSup S / 2 < sSup S by linarith)
    exact ⟨j,hj,fun k hk => (hs k hk).trans (by linarith)⟩
  choose a pa qa using ha
  obtain ⟨g,hg,h₁,h₂⟩ := (hc a pa).scale (by norm_num : (0:ℝ)≤2)
  exact ⟨g,hg,h₁,h₂.mono (fun z hz => ⟨hz.1,fun i hi => (qa z i hi).trans hz.2⟩)⟩

def farCost (D : Trial) (b : Budget) (u : ℝ) (j : ℕ) (q : Level) :=
  primary b u*(∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q)+secondary b u*(2:ℝ)^j

theorem optional_uniform (d : b.Valid D χ t) (hu : 0<u) (p q : Level) (j : ℕ) :
    ∃ g : Z → ℝ, Integrable g χ ∧ (∫ z, g z ∂χ)≤2*farCost D b u j q ∧
      ∀ᵐ z ∂χ, 0≤g z ∧ ∀ v : Option Level, (∀ s∈v, Moving.eligible b (t z) p s) →
        optionalMoment D d.localEstimates.ht b.w (b.j+1) j (t z) q v ≤ g z := by
  refine uniform_choice (fun z v => ∀ s∈v, Moving.eligible b (t z) p s)
    (fun z => optionalMoment D d.localEstimates.ht b.w (b.j+1) j (t z) q)
    (fun _ => ⟨none,by simp⟩)
    (fun _ => optionalMoment_nonneg D d.localEstimates.hN d.localEstimates.ht _ _ _ _ _)
    (fun _ => ⟨_,optionalMoment_bound D d.localEstimates.hN d.localEstimates.ht _ _ _ _ _⟩) ?_
  intro a ha
  let G z := projectedLocal D (t z) b.w (b.j+1) (a z)
  have hG z : Readout D b (t z) p (G z) := projectedLocal_readout D b _ _ (a z) (ha z)
  exact (fixedPairPower_majorant d hu q p j G (.of_forall hG)).mono
    (.of_forall fun z => (optionalMoment_integral D d.localEstimates.hN d.localEstimates.ht _ _ _ _ _ _).le)

end
end SKSharp.Heat.Spine
