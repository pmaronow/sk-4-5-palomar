module
public import SX.Short.Statements.ShiftGroups

namespace SKSharp.Short.Proofs

open MeasureTheory Filter
open scoped Classical

private lemma ae_list_forall {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {α : Type}
    (L : List α) (Q : α → Z → Prop) (h : ∀ R ∈ L, ∀ᵐ z ∂μ, Q R z) :
    ∀ᵐ z ∂μ, ∀ R ∈ L, Q R z := by
  induction L with
  | nil => exact Filter.Eventually.of_forall fun z R hR => by simp at hR
  | cons R L ih =>
    filter_upwards [h R (by simp), ih (fun R' hR' => h R' (by simp [hR']))] with z h1 h2
    intro R' hR'
    rcases List.mem_cons.1 hR' with rfl | hR''
    · exact h1
    · exact h2 R' hR''

private lemma list_kept_split {α : Type} {reg : α → Prop} {inst : DecidablePred reg}
    (L : List α) (X Y Z W : α → ℝ) (δ : ℝ)
    (h : ∀ R ∈ L, reg R → X R - Y R = Z R + δ * W R) :
    (L.map fun R => if reg R then X R else 0).sum - (L.map fun R => if reg R then Y R else 0).sum =
      (L.map fun R => if reg R then Z R else 0).sum +
        δ * (L.map fun R => if reg R then W R else 0).sum := by
  induction L with
  | nil => simp
  | cons R L ih =>
    have hR := h R (by simp)
    have ih' := ih (fun R' hR' => h R' (by simp [hR']))
    by_cases hr : reg R
    · have e := hR hr
      simp only [List.map_cons, List.sum_cons, hr, ↓reduceIte]
      linear_combination e + ih'
    · simp only [List.map_cons, List.sum_cons, hr, ↓reduceIte]
      linear_combination ih'

public theorem ShortShiftSplit : SKSharp.ShortShiftSplitStatement := by
  intro Z _ s a
  apply Filter.Eventually.of_forall
  intro k
  apply Filter.Eventually.of_forall
  intro n x _ u _ f w _ hP
  have hL : u.Local f w a := hP.1
  have hTr : u.TraceRows f w := hP.2.1.1
  have hFib : u.Fibers f w := hP.2.1.2
  have hCo : u.CompleteRows f w := hP.2.2.1
  have hOrd : u.OrdinaryRows f w := hP.2.2.2
  show u.SplitRows f w

  obtain ⟨-, hStage, -⟩ := hL
  have hSt : ∀ᵐ z ∂u.χ, SKSharp.UpperFlank.upperShift x.r x.A w.length ≤ u.δ w.length z := by
    have h := hStage
    simp only [SKSharp.ShortRun.Stage] at h
    exact h.2.2.mono fun z hz => hz.1
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hA : 0 < x.A := by linarith [x.one]
  have hδ : ∀ᵐ z ∂u.χ, 0 < u.δ w.length z :=
    hSt.mono fun z hz => lt_of_lt_of_le (SKSharp.UpperFlank.upperShift_pos hr hA _) hz
  intro d

  have hOr : ∀ᵐ z ∂u.χ, ∀ R ∈ d.c.rs, d.regular R →
      u.routeValue f w d R true z - u.routeValue f w d R false z =
        u.hold f w d.c R z + u.δ w.length z * (u.turn f w d.c R z + u.flip f w d.c R z) :=
    ae_list_forall d.c.rs
      (fun R z => d.regular R → u.routeValue f w d R true z - u.routeValue f w d R false z =
        u.hold f w d.c R z + u.δ w.length z * (u.turn f w d.c R z + u.flip f w d.c R z))
      fun R _ => by
        by_cases hr' : d.regular R
        · filter_upwards [hOrd d R hr'] with z hz
          exact fun _ => hz
        · exact Filter.Eventually.of_forall fun z h => absurd h hr'
  have hKey : ∀ᵐ z ∂u.χ,
      (d.c.rs.map fun R => if d.regular R then u.routeValue f w d R true z else 0).sum -
        (d.c.rs.map fun R => if d.regular R then u.routeValue f w d R false z else 0).sum =
      (d.c.rs.map fun R => if d.regular R then u.hold f w d.c R z else 0).sum +
        u.δ w.length z *
          (d.c.rs.map fun R => if d.regular R then u.turn f w d.c R z + u.flip f w d.c R z else 0).sum := by
    filter_upwards [hOr] with z hz
    exact list_kept_split (reg := d.regular) d.c.rs (fun R => u.routeValue f w d R true z)
      (fun R => u.routeValue f w d R false z) (fun R => u.hold f w d.c R z)
      (fun R => u.turn f w d.c R z + u.flip f w d.c R z) (u.δ w.length z) hz

  have hLs : ∀ᵐ z ∂u.χ, ∀ l, u.family f w d l true z - u.family f w d l false z =
      u.twigE f w d l z + u.δ w.length z * u.twigL f w d l z :=
    ae_all_iff.2 fun l => by
      filter_upwards [hCo d l true, hCo d l false, hδ] with z h1 h2 h3
      have hd : u.δ w.length z ≠ 0 := h3.ne'
      have key : ∀ X : ℝ, u.δ w.length z * (X / u.δ w.length z) = X := fun X => by
        field_simp
      simp only [SKSharp.ShortRun.twigE, SKSharp.ShortRun.twigL]
      rw [key]
      linear_combination h1 - h2
  filter_upwards [hTr d true, hTr d false, hFib d true, hFib d false, hKey, hLs] with
    z h1 h2 h3 h4 hk hl
  have hsum : ∑ l, u.family f w d l true z - ∑ l, u.family f w d l false z =
      ∑ l, u.twigE f w d l z + u.δ w.length z * ∑ l, u.twigL f w d l z := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => hl l
  simp only [SKSharp.ShortRun.kept, SKSharp.ShortRun.zeroDiff, SKSharp.ShortRun.shiftE,
    SKSharp.ShortRun.shiftL] at h3 h4 ⊢
  linear_combination h1 - h2 + h3 - h4 + (f.Q.alpha^2/8) * hk + (f.Q.alpha^2/8) * hsum

end SKSharp.Short.Proofs
