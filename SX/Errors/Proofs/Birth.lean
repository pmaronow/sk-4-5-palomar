module
public import SX.Errors.Statements.Run

namespace SKSharp.Errors.Proofs

open SKSharp SKSharp.Heat SKUpper

private theorem twig_size_eq {X : Type} (x : X) :
    SKSharp.Heat.CompactTree.size (SKSharp.Heat.CompactTree.twig x) = 1 := by
  simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.size]

private theorem twig_labels_eq {X : Type} (x : X) :
    SKSharp.Heat.CompactTree.labels (SKSharp.Heat.CompactTree.twig x) = x ::ₘ (0 : Multiset X) := by
  simp [SKSharp.Heat.CompactTree.twig, SKSharp.Heat.CompactTree.labels]

private theorem errNext_cons {X : Type} (p : SKUpper.Level) (u v x : X)
    (hxu : x ≠ u) (P : SKSharp.Heat.CompactForest X) (hP : SKSharp.ErrProtected p u v P) :
    SKSharp.errNext p u v x P (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P) := by
  unfold SKSharp.errNext
  have hord : SKSharp.Heat.CompactTree.orderedForest p
      (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P) := by
    show (∀ q cs, SKSharp.Heat.CompactTree.twig x = SKSharp.Heat.CompactTree.fork q cs → p < q) ∧
      SKSharp.Heat.CompactTree.orderedForks (SKSharp.Heat.CompactTree.twig x) ∧
      SKSharp.Heat.CompactTree.orderedForest p P
    exact ⟨fun q cs h => by simp [SKSharp.Heat.CompactTree.twig] at h, trivial, hP.ordered⟩
  have hlat : SKSharp.Heat.CompactTree.forestAfter p
      (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P) := by
    show SKSharp.Heat.CompactTree.forksAfter p (SKSharp.Heat.CompactTree.twig x) ∧
      SKSharp.Heat.CompactTree.forestAfter p P
    exact ⟨trivial, hP.later⟩
  have hsep : SKSharp.Scalar.separatedAtFork u v
      (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P) := by
    show ¬(u ∈ SKSharp.Heat.CompactTree.labels (SKSharp.Heat.CompactTree.twig x) ∧
        v ∈ SKSharp.Heat.CompactTree.labels (SKSharp.Heat.CompactTree.twig x)) ∧
      SKSharp.Scalar.separatedAtFork u v P
    refine ⟨fun h => hxu ?_, hP.apart⟩
    have h2 := h.1
    rw [twig_labels_eq] at h2
    have h3 : u = x := by simpa using h2
    exact h3.symm
  have harity : 2 ≤ (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P).length := by
    show 2 ≤ 1 + P.length
    have := hP.arity
    omega
  have hlab : SKSharp.Heat.CompactTree.forestLabels
      (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P) =
      x ::ₘ SKSharp.Heat.CompactTree.forestLabels P := by
    show SKSharp.Heat.CompactTree.labels (SKSharp.Heat.CompactTree.twig x) +
      SKSharp.Heat.CompactTree.forestLabels P = _
    rw [twig_labels_eq]
    simp
  have hsz : (SKSharp.Heat.CompactForest.cons (SKSharp.Heat.CompactTree.twig x) P).size ≤
      P.size + 2 := by
    show SKSharp.Heat.CompactTree.size (SKSharp.Heat.CompactTree.twig x) + P.size ≤ P.size + 2
    rw [twig_size_eq]
    omega
  exact ⟨⟨hord, hlat, harity, hsep⟩, hlab, hsz⟩

public theorem Birth : SKSharp.ErrBirthStatement := by
  intro D p hdata X u v x hxu _hxv P hP hsize U
  have hleft := hdata.left
  have hright := hdata.right
  have hlen : 2 ≤ P.length := hP.arity
  have hh : P.length ≤ 10 := (SKSharp.Heat.CompactForest.length_le_size P).trans hsize
  have hU : U.length = 1 + P.length := rfl
  have hc : ¬ (U.length = 2) := by
    rw [hU]
    omega
  have hW : SKSharp.errWeight D p U.length = 1 := by
    unfold SKSharp.errWeight
    simp [hc]
  have ha1 : |SKUpper.cdf D p| ≤ 1 := by
    have h := hdata.bound.left p
    rw [hleft, Real.norm_eq_abs] at h
    exact h
  refine ⟨errNext_cons p u v x hxu P hP, ?_⟩
  rw [hleft, hright, hW, mul_one]
  by_cases h2 : P.length = 2
  · have hE : SKSharp.errWeight D p P.length = SKSharp.errGain D p := by
      unfold SKSharp.errWeight
      simp [h2]
    rw [hE]
    have hc0 : 0 ≤ SKUpper.cdf D p := Paper.parisiCDF_nonneg D.profile.val (p : ℝ)
    have hv0 : 0 ≤ (SKUpper.varianceMap D p : ℝ) := (SKUpper.varianceMap D p).2.1
    have hcoef : SKUpper.cdf D p - (P.length : ℝ) * SKUpper.cdf D p = -SKUpper.cdf D p := by
      rw [h2]
      push_cast
      ring
    rw [hcoef, abs_neg, abs_of_nonneg hc0]
    unfold SKSharp.errGain
    linarith
  · have hE : SKSharp.errWeight D p P.length = 1 := by
      unfold SKSharp.errWeight
      simp [h2]
    rw [hE, mul_one]
    have hn : (P.length : ℝ) ≤ 10 := by exact_mod_cast hh
    have hn0 : (0:ℝ) ≤ P.length := Nat.cast_nonneg _
    obtain ⟨hlo, hhi⟩ := abs_le.mp ha1
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hn0 (by linarith : (0:ℝ) ≤ 1 - SKUpper.cdf D p)]
    · nlinarith [mul_nonneg hn0 (by linarith : (0:ℝ) ≤ SKUpper.cdf D p + 1)]

end SKSharp.Errors.Proofs
