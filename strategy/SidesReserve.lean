module
public import SidesFrame
public import SidesEnvelope

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

lemma side_size (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (n : ℕ) (hB : 0 ≤ B)
    (h : replicaMoment D b w (n*2) ≤ B^(n*2)) :
    MomentBound (law D) 2 (sidePair D b w n) (B^n) := by
  let F := fun z : PairSpin D => (overlap D.N z.1 z.2 - expectedSelfOverlap D b) / w
  have h₁ := branchBound (a := b) (F := F) (p := n*2) hN ht hB h
  have h₂ : MomentBound (law D) 2 (oneLeaf D b w n) (B^n) :=
    (h₁.abs.power (j := n) (p := 2)).kernel
  have h₃ := h₂.cond (m := past D b) (by norm_num)
  have hm := (side_known hN ht b w n).mono (pastLe hN ht b) le_rfl
  exact h₃.mono hm.aestronglyMeasurable
    ((sidePair_cond hN ht b w n).mono fun ω hω => (congrArg abs hω).le)

def charge (n : ℕ) (B : ℝ) := 7*(4^n)^3 * (B^n+B^n+B^n)

lemma reserve_size (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {G : Point D → ℝ} (hg : MomentBound (law D) (n*2) G B)
    (h : replicaMoment D b 1 (n*2) ≤ B^(n*2)) :
    MomentBound (law D) 2 (reserve D b n G B) (charge n B) := by
  have hs := side_size hN ht n hg.nonneg h
  have h₂ := ((hs.add hg.power (by norm_num)).add
    (MomentBound.const (law D) 2 (B^n)) (by norm_num)).scale (7*(4^n)^3)
  rw [abs_of_nonneg (pow_nonneg hg.nonneg _),abs_of_nonneg (by positivity : (0:ℝ) ≤ 7*(4^n)^3)] at h₂
  exact h₂

theorem side_window {I : Set Level} [Nonempty I] (d : Frame D l r π σ W)
    (hk : 2 ≤ k) (hb : b ∈ Icc l r) (hi : ∀ a ∈ I, a ∈ Icc l r)
    (ha : ∀ a ∈ I, a < b) (hR : ∀ a ∈ I, riskRadius D a b k ≤ B)
    (hd : MomentBound (law D) ((2*k)*2) (disp D l r) C)
    (hv : MomentBound (law D) ((2*k)*2) (devPeak D l r) C)
    (hB : W+6*C ≤ B) (h : replicaMoment D b 1 ((2*k)*2) ≤ B^((2*k)*2)) :
    ∃ U, MomentBound (law D) 2 U (2*charge (2*k) B) ∧
      (∀ ω, U ω ∈ Icc (0:ℝ) ((2/|1|)^(2*k))) ∧ ∀ a ∈ I, sidePair D a 1 (2*k) ≤ᵐ[law D] U := by
  have hg := (guard_size d (by omega) hd hv).enlarge hB
  have hz := reserve_size d.size d.active hg h
  have he (a : I) := (covers d (hi a a.property) hb).receive d.size d.active (ha a a.property)
    hg.bounded hk (hR a a.property)
  have hm : Monotone (fun a : I => past D a) := fun _ _ h => pastMono D h
  obtain ⟨U,hu,hr,hf⟩ := maximal_ae (n := 0) hm (fun _ => pastLe d.size d.active _)
    (fun a => side_known d.size d.active a 1 (2*k))
    (fun a ω => ⟨sidePair_nonneg D a 1 _ ω, sidePair_bound D a 1 _ ω⟩) hz he
  exact ⟨U,hu,hr,fun a ha => hf ⟨a,ha⟩⟩

end
end SKSharp.Sides
