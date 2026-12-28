module
public import SKUpper.Marked.Leaves
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Set
open scoped Topology
namespace SKUpper.Marked

private abbrev unitSegment : Set ℝ := Icc 0 1

private theorem rectangle {F U V : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hF : ∀ x ∈ unitSegment, ∀ y ∈ unitSegment, HasDerivWithinAt (fun s => F s y) (U x y) unitSegment x)
    (hU : ∀ x ∈ unitSegment, ∀ y ∈ unitSegment, HasDerivWithinAt (U x) (V x y) unitSegment y) :
    ∃ x ∈ Ioo 0 t, ∃ y ∈ Ioo 0 t,
      V x y = ((F t t - F t 0) - (F 0 t - F 0 0)) / t ^ 2 := by
  have sub : Icc 0 t ⊆ unitSegment := Icc_subset_Icc_right ht'
  have z : (0 : ℝ) ∈ unitSegment := by simp [unitSegment]
  have tt : t ∈ unitSegment := ⟨ht.le,ht'⟩
  have interior {x : ℝ} (hx : x ∈ Ioo 0 t) : unitSegment ∈ 𝓝 x :=
    Icc_mem_nhds hx.1 (hx.2.trans_le ht')
  have diff (x : ℝ) (hx : x ∈ unitSegment) :=
    (hF x hx t tt).sub (hF x hx 0 z)
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope (fun x => F x t - F x 0)
    (fun x => U x t - U x 0) ht
    (fun x hx => ((diff x (sub hx)).continuousWithinAt).mono sub)
    (fun x hx => (diff x (sub (Ioo_subset_Icc_self hx))).hasDerivAt (interior hx))
  have dx := hU x (sub (Ioo_subset_Icc_self hx))
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope (U x) (V x) ht
    (fun y hy => ((dx y (sub hy)).continuousWithinAt).mono sub)
    (fun y hy => (dx y (sub (Ioo_subset_Icc_self hy))).hasDerivAt (interior hy))
  refine ⟨x,hx,y,hy,?_⟩
  rw [ey, ex, sub_zero, div_div, pow_two]

private theorem corner_eq (v : List (Fin 2) → ℝ → ℝ → ℝ)
    (h₀ : ∀ moves : List (Fin 2), moves.length ≤ 1 → ∀ x ∈ unitSegment, ∀ y,
      HasDerivWithinAt (fun s => v moves s y) (v (moves++[0]) x y) unitSegment x)
    (h₁ : ∀ moves : List (Fin 2), moves.length ≤ 1 → ∀ x y, y ∈ unitSegment →
      HasDerivWithinAt (v moves x) (v (moves++[1]) x y) unitSegment y)
    (c01 : ContinuousWithinAt (Function.uncurry (v [0,1])) (unitSegment ×ˢ unitSegment) (0,0))
    (c10 : ContinuousWithinAt (Function.uncurry (v [1,0])) (unitSegment ×ˢ unitSegment) (0,0)) :
    v [0,1] 0 0 = v [1,0] 0 0 := by
  apply eq_of_forall_dist_le
  intro ε hε
  have half := half_pos hε
  obtain ⟨d,hd,h1⟩ := Metric.continuousWithinAt_iff.mp
    c01 (ε/2) half
  obtain ⟨e,he,h2⟩ := Metric.continuousWithinAt_iff.mp
    c10 (ε/2) half
  let t := min 1 (min d e)
  have ht : 0 < t := lt_min (by norm_num) (lt_min hd he)
  have ht' : t ≤ 1 := min_le_left _ _
  have inside {a b : ℝ} (ha : a ∈ Ioo 0 t) (hb : b ∈ Ioo 0 t) :
      (a,b) ∈ unitSegment ×ˢ unitSegment := ⟨⟨ha.1.le,ha.2.le.trans ht'⟩,⟨hb.1.le,hb.2.le.trans ht'⟩⟩
  have near {a b : ℝ} (ha : a ∈ Ioo 0 t) (hb : b ∈ Ioo 0 t) :
      dist (a,b) ((0,0) : ℝ × ℝ) < t := by
    change max (dist a 0) (dist b 0) < t
    simpa [Real.dist_eq, abs_of_pos ha.1, abs_of_pos hb.1] using max_lt ha.2 hb.2
  obtain ⟨x,hx,y,hy,hxy⟩ := rectangle (F := v []) (U := v [0]) (V := v [0,1]) ht ht'
    (fun x hx y _ => h₀ [] (by decide) x hx y) (fun x _ y hy => h₁ [0] (by decide) x y hy)
  obtain ⟨b,hb,a,ha,hab⟩ := rectangle (F := fun b a => v [] a b) (U := fun b a => v [1] a b)
    (V := fun b a => v [1,0] a b) ht ht'
    (fun y hy x _ => h₁ [] (by decide) x y hy) (fun y _ x hx => h₀ [1] (by decide) x hx y)
  have eqv : v [0,1] x y = v [1,0] a b := by rw [hxy,hab]; ring
  have first : dist (v [0,1] x y) (v [0,1] 0 0) < ε/2 :=
    h1 (inside hx hy) ((near hx hy).trans_le ((min_le_right _ _).trans (min_le_left d e)))
  have second : dist (v [1,0] a b) (v [1,0] 0 0) < ε/2 :=
    h2 (inside ha hb) ((near ha hb).trans_le ((min_le_right _ _).trans (min_le_right d e)))
  calc
    _ ≤ dist (v [0,1] 0 0) (v [0,1] x y) + dist (v [0,1] x y) (v [1,0] 0 0) := dist_triangle _ _ _
    _ ≤ ε := by
      rw [dist_comm (v [0,1] 0 0), eqv]
      rw [eqv] at first
      linarith

private theorem square_axis (x y : ℝ) (c : Fin 2) (s : ℝ) :
    sourceAxis (squareParameters x y) c s =
      if c = 0 then squareParameters s y else squareParameters x s := by
  funext i
  fin_cases c <;> fin_cases i <;> simp [sourceAxis, squareParameters, Function.update]

theorem mixedSourceCorner (slopes : SourceSlopesStatement) (corner : CornerContinuityStatement) :
    MixedSourceCornerStatement := by
  intro D K tag hD A hA factors hf
  let v := fun (moves : List (Fin 2)) (x y : ℝ) => sourceJet A (squareParameters x y) moves factors
  have h₀ (moves : List (Fin 2)) (hm : moves.length ≤ 1) (x : ℝ) (hx : x ∈ unitSegment) (y : ℝ) :
      HasDerivWithinAt (fun s => v moves s y) (v (moves++[0]) x y) unitSegment x := by
    have h := slopes D K tag hD A hA factors hf moves (squareParameters x y) 0 hm
    simp only [square_axis, ite_true] at h
    have coord : ((squareParameters x y 0 : Level) : ℝ) = x := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hx]
    simpa only [v, coord] using h
  have h₁ (moves : List (Fin 2)) (hm : moves.length ≤ 1) (x y : ℝ) (hy : y ∈ unitSegment) :
      HasDerivWithinAt (v moves x) (v (moves++[1]) x y) unitSegment y := by
    have h := slopes D K tag hD A hA factors hf moves (squareParameters x y) 1 hm
    simp only [square_axis, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    have coord : ((squareParameters x y 1 : Level) : ℝ) = y := by
      simp [squareParameters, sourceParameter, projIcc_of_mem _ hy]
    simpa only [v, coord] using h
  exact corner_eq v h₀ h₁ (corner D K tag hD A hA factors hf 0 1 (by decide))
    (corner D K tag hD A hA factors hf 1 0 (by decide))

end SKUpper.Marked
