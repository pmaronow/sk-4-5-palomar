module
public import DelaySingle

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Delay
noncomputable section

def pairing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (F X : Ω → ℝ) :=
  ∫ ω, F ω * X ω^(n+1) ∂P

variable {Ω : Type*} {m l m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G W X : Ω → ℝ} {n : ℕ} {a B δ : ℝ}

lemma pairing_sub (n : ℕ) (hf : MemLp F ⊤ P) (hg : MemLp G ⊤ P) (hx : MemLp X ⊤ P) :
    pairing P n F X - pairing P n G X = pairing P n (F-G) X := by
  have hv := Power.boundedPow hx (n+1)
  unfold pairing
  rw [← integral_sub ((bounded_mul hf hv).integrable le_top)
    ((bounded_mul hg hv).integrable le_top)]
  simp only [Pi.sub_apply, sub_mul]

lemma Dual.project (d : Dual P n W) (hm : m ≤ m₀) {H : Ω → ℝ}
    (hh : H =ᵐ[P] P[F|m]) (hf : MemLp F ⊤ P) :
    pairing P n H W = pairing P n F (root P m n W) := by
  have hv := Power.boundedPow d.bounded (n+1)
  unfold pairing
  rw [← show (∫ ω, P[F|m] ω * W ω^(n+1) ∂P) = ∫ ω, H ω * W ω^(n+1) ∂P from
    integral_congr_ae (hh.symm.mul (Filter.EventuallyEq.refl _ _)), reverse_pull hm hf hv]
  apply integral_congr_ae
  filter_upwards [d.conditional m] with ω h
  rw [h.2]

lemma Dual.known (d : Dual P n W) (hm : m ≤ m₀)
    (hg : MemLp G ⊤ P) (hgm : StronglyMeasurable[m] G) :
    pairing P n G W = pairing P n G (root P m n W) := by
  apply d.project hm _ hg
  rw [condExp_of_stronglyMeasurable hm hgm (hg.integrable le_top)]

lemma diff_le {a b c d e p : ℝ} (hu : |a-b| ≤ e) (hv : |c-d| ≤ e) (hw : |b-d| ≤ p) :
    |a-c| ≤ 2*e+p := by
  have h := abs_add_le (a-b) (b-d)
  have h' := abs_add_le ((a-b)+(b-d)) (d-c)
  rw [abs_sub_comm d c] at h'
  rw [show a-c = (a-b)+(b-d)+(d-c) from by ring]
  linarith only [h,h',hu,hv,hw]

theorem Dual.delay (d : Dual P n W) (hlm : l ≤ m) (hm : m ≤ m₀)
    (hf : MemLp F ⊤ P) {H : Ω → ℝ} (hh : H =ᵐ[P] P[F|l])
    (hg : MemLp G ⊤ P) (hgm : StronglyMeasurable[m] G)
    (hb : 0 < B) (hgB : (∫ ω, |G ω|^(n+2) ∂P) ≤ B^(n+2))
    (hδ : 0 < δ) (he : (∫ ω, |F ω-G ω|^(n+2) ∂P) ≤ δ^(n+2)) (ha : 0 < a) :
    |pairing P n F W - pairing P n H W| ≤
      4 * δ + 3 * a * B + ((n:ℝ)+1)^3 * B / a * (price P m n W - price P l n W) := by
  have hl := hlm.trans hm
  have hv : |pairing P n G W - pairing P n G (root P l n W)| ≤
        3 * a * B + ((n:ℝ)+1)^3 * B / a * (price P m n W - price P l n W) := by
    rw [d.known hm hg hgm]
    unfold pairing
    rw [← integral_sub ((bounded_mul hg (Power.boundedPow (d.root_bounded hm) _)).integrable le_top)
      ((bounded_mul hg (Power.boundedPow (d.root_bounded hl) _)).integrable le_top)]
    simp_rw [← mul_sub]
    exact d.move hlm hm hg hb hgB ha
  rw [d.project hl hh hf, show 4 * δ = 2 * (2 * δ) by ring,add_assoc]
  refine diff_le ?_ ?_ hv
  · rw [pairing_sub _ hf hg d.bounded]
    exact d.pair (hf.sub hg) hδ he
  rw [pairing_sub _ hf hg (d.root_bounded hl)]
  exact (d.atLevel hl).pair (hf.sub hg) hδ he

end
end SKSharp.Delay
