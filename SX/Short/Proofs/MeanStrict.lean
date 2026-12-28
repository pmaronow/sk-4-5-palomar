module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKUpper
open scoped Classical

private lemma vcmt_of_geometry {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    VarianceClockMassTransport x.D := by
  have g := x.geometry
  unfold ShortBandGeometry at g
  exact g.2.2.1

public theorem MeanStrict : SKSharp.Mean.StrictStatement := by
  intro hExp s n x f p hp
  dsimp only [SKSharp.Mean.Point] at hp
  obtain ⟨hdom, -, hY, hX, -⟩ := hp
  have hcard : shortTiePool.card = 4 + 1 := by simp [shortTiePool]
  have key := hExp x.D f.m f.hm f.size f.ht f.hc (vcmt_of_geometry x) 0 4 shortTiePool
    (by norm_num) hcard (SKSharp.Mean.chart p) hdom
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (by unfold Heat.Sites.Casts; intro w; rfl)
    (by unfold Heat.Sites.Invariant; intro π w; rfl)
    (by unfold Heat.Sites.IgnoresMovingPair; intro z z' _; rfl)
  obtain ⟨o1, o2, o3, o4, h0, h1, h2, hX', hE⟩ := key
  rw [hX] at hX'
  have e0 : f.meanEntry p 0 = imageGamma x.D (varianceMap x.D p) := by
    have h := h0
    rw [hY] at h
    exact h.trans (mul_one _)
  have e1 : f.meanEntry p 1 = 0 := h1 (fun _ => rfl)
  have e2 : f.meanEntry p 2 = 0 := by
    have h := h2
    rw [hY, hX] at h
    exact h.trans (by simp)
  dsimp only [SKSharp.Mean.Strict]
  refine ⟨o1, o2, o3, o4, e0, e1, e2, ?_⟩
  change expectedSelfOverlap x.D p = (∑ i, f.meanEntry p i) + _ at hX'
  refine le_trans (le_of_eq (congrArg abs ?_)) (le_trans hE (le_of_eq rfl))
  unfold SKSharp.ShortFrame.meanRest
  linarith [hX']

end SKSharp.Short.Proofs
