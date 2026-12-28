module
public import SidesAverage
public import PathProjection

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

def tested (D : Trial) (H F : Point D → ℝ) := ∫ ω, H ω * F ω ∂law D

lemma test_mono {F G : Point D → ℝ} (hH : MemLp H ⊤ (law D)) (hn : ∀ ω, 0 ≤ H ω)
    (hf : MemLp F ⊤ (law D)) (hg : MemLp G ⊤ (law D)) (h : F ≤ᵐ[law D] G) :
    tested D H F ≤ tested D H G :=
  integral_mono_ae ((Delay.bounded_mul hH hf).integrable le_top)
    ((Delay.bounded_mul hH hg).integrable le_top)
    (h.mono fun ω hω => mul_le_mul_of_nonneg_left hω (hn ω))

lemma test_add {F G : Point D → ℝ} (hH : MemLp H ⊤ (law D))
    (hf : MemLp F ⊤ (law D)) (hg : MemLp G ⊤ (law D)) :
    tested D H (F + G) = tested D H F + tested D H G := by
  simp only [tested,Pi.add_apply,mul_add]
  exact integral_add ((Delay.bounded_mul hH hf).integrable le_top)
    ((Delay.bounded_mul hH hg).integrable le_top)

lemma test_scale (C : ℝ) (H F : Point D → ℝ) :
    tested D H (fun ω => C * F ω) = C * tested D H F := by
  simp only [tested,mul_left_comm _ C,integral_const_mul]

lemma test_const (H : Point D → ℝ) (C : ℝ) :
    tested D H (fun _ => C) = (∫ ω, H ω ∂law D) * C :=
  integral_mul_const _ _

def axial (D : Trial) (a q : Level) (n : ℕ) (ω : Point D) :=
  |⟪x D a ω,residual D q ω⟫_ℝ|^n

lemma axial_bound (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a q : Level) (n : ℕ) :
    MemLp (axial D a q n) ⊤ (law D) :=
  Power.boundedPow (projBounded hN ht (Thermal.xAdapted hN ht a) (meanNorm D _) q).abs _

lemma test_axis (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (haq : a ≤ q)
    (hm : Measurable[past D a] H) (hH : MemLp H ⊤ (law D)) (n : ℕ) :
    tested D H (axis D a q n) = tested D H (axial D a a n) := by
  have he : axis D a q n =ᵐ[law D] (law D)[axial D a a n|past D q] :=
    redraw hN ht (a := q) (F := fun z => linear D a n z.2 z.1)
      (fun i => (linear_known hN ht a n i).mono (pastMono D haq)) (linear_bound hN ht a n)
  unfold tested
  rw [Delay.pull (pastLe hN ht q) (hm.stronglyMeasurable.mono (pastMono D haq))
    hH (axial_bound hN ht a a n)]
  exact integral_congr_ae (he.mono fun ω h => congrArg (H ω * ·) h)

lemma raw_bound (D : Trial) (q : Level) (n : ℕ) :
    MemLp (drawPair D q (rawPair D q n)) ⊤ (law D) :=
  pair_bound D q fun _ _ => memLp_const _

lemma test_translate (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (haq : a ≤ q)
    (hm : Measurable[past D a] H) (hH : MemLp H ⊤ (law D)) (hn : ∀ ω, 0 ≤ H ω)
    {K J : Configuration D.N → Configuration D.N → Point D → ℝ}
    (hK : MemLp (drawPair D q K) ⊤ (law D)) (hJ : MemLp (drawPair D q J) ⊤ (law D))
    (h : ∀ i j ω, K i j ω ≤ 4^n *
      (J i j ω + linear D a n i ω + linear D a n j ω + shiftPower D a q n ω)) :
    tested D H (drawPair D q K) ≤ 4^n *
      (tested D H (drawPair D q J) + tested D H (axial D a a n) +
        tested D H (axial D a a n) + tested D H (shiftPower D a q n)) := by
  have ha : MemLp (axis D a q n) ⊤ (law D) := sample_bound D q (linear_bound hN ht a n)
  have hs := shift_bounded hN ht a q n
  refine (test_mono hH hn hK (((hJ.add ha).add ha).add hs |>.const_mul (4^n))
    (.of_forall (translate_pair D a q n h))).trans_eq ?_
  simp only [test_scale,test_add hH ((hJ.add ha).add ha) hs,
    test_add hH (hJ.add ha) ha,test_add hH hJ ha,test_axis hN ht haq hm hH n]

end
end SKSharp.Sides
