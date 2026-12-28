module
public import SX.Short.Statements.MovingDistinct

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Scalar
open SKSharp.Thermal SKSharp.MovingPlacement

noncomputable section

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem static_piece {h : ℕ} (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ}
    (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (x' : SKSharp.MovingPlacement.N h) (a : ClockLevel)
    (S : Spine (SKSharp.MovingPlacement.N h))
    (F G : Spine (SKSharp.MovingPlacement.N h) → ℝ)
    (hF : ok F) (hG : ok G) :
    S.outside w x' a (fun P => F P - G P) = S.outside w x' a F - S.outside w x' a G := by
  obtain ⟨hFm, B, hB⟩ := hF
  obtain ⟨hGm, C, hC⟩ := hG
  have hB0 : (0:ℝ) ≤ max B 0 := le_max_right _ _
  have hBF : ∀ P, ‖F P‖ ≤ max B 0 := fun P => by
    rw [Real.norm_eq_abs]; exact (hB P).trans (le_max_left _ _)
  have hCG : ∀ P, ‖G P‖ ≤ max C 0 := fun P => by
    rw [Real.norm_eq_abs]; exact (hC P).trans (le_max_left _ _)
  exact SKSharp.Heat.Spine.outside_static_sub w hw hB0 hL hR x' a S F G hFm hGm hBF hCG

private theorem small_bound {h : ℕ} (w : CompactWeights) [IsFiniteMeasure w.free] {b m B : ℝ}
    (hw : w.Bounded b m) (hB₀ : 0 ≤ B) (x' : SKSharp.MovingPlacement.N h) (a : ClockLevel)
    (S : Spine (SKSharp.MovingPlacement.N h)) (F : Spine (SKSharp.MovingPlacement.N h) → ℝ)
    (hF : ∀ Q, ‖F Q‖ ≤ B) :
    0 ≤ (1+2*b+m)*((S.size+2:ℕ):ℝ)^2*B ∧
      ∀ P : Spine (SKSharp.MovingPlacement.N h), P.size ≤ S.size+2 →
        ‖P.outside w x' a F‖ ≤ (1+2*b+m)*((S.size+2:ℕ):ℝ)^2*B := by
  have hK : (0:ℝ) ≤ 1+2*b+m := by linarith [hw.b_nonneg, hw.m_nonneg]
  refine ⟨mul_nonneg (mul_nonneg hK (sq_nonneg _)) hB₀, fun P hP => ?_⟩
  have hsq : ((P.size:ℕ):ℝ)^2 ≤ ((S.size+2:ℕ):ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hP) 2
  exact (SKSharp.Heat.Spine.outside_bound w hw hB₀ x' a P F (fun Q _ => hF Q)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK) hB₀)

private theorem nested_piece {h : ℕ} (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ}
    (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (x0 x1 : SKSharp.MovingPlacement.N h) (a : ClockLevel)
    (S : Spine (SKSharp.MovingPlacement.N h))
    (F G : Spine (SKSharp.MovingPlacement.N h) → ℝ)
    (hF : ok F) (hG : ok G) :
    S.outside w x0 a (fun P => P.outside w x1 a (fun R => F R - G R)) =
      S.outside w x0 a (fun P => P.outside w x1 a F) -
        S.outside w x0 a (fun P => P.outside w x1 a G) := by
  have hin : ∀ P : Spine (SKSharp.MovingPlacement.N h),
      P.outside w x1 a (fun R => F R - G R) = P.outside w x1 a F - P.outside w x1 a G :=
    fun P => static_piece w hw hL hR x1 a P F G hF hG
  simp only [hin]
  obtain ⟨hFm, B, hB⟩ := hF
  obtain ⟨hGm, C, hC⟩ := hG
  have hBF : ∀ Q, ‖F Q‖ ≤ max B 0 := fun Q => by
    rw [Real.norm_eq_abs]; exact (hB Q).trans (le_max_left _ _)
  have hCG : ∀ Q, ‖G Q‖ ≤ max C 0 := fun Q => by
    rw [Real.norm_eq_abs]; exact (hC Q).trans (le_max_left _ _)
  have hfm := SKSharp.Heat.SpineTestMeasurable.outside_each (F := fun _ : Unit => F) hFm w hL hR x1 a
  have hgm := SKSharp.Heat.SpineTestMeasurable.outside_each (F := fun _ : Unit => G) hGm w hL hR x1 a
  obtain ⟨hKf, hBf⟩ := small_bound w hw (le_max_right B 0) x1 a S F hBF
  obtain ⟨hKg, hBg⟩ := small_bound w hw (le_max_right C 0) x1 a S G hCG
  exact SKSharp.Heat.Spine.outside_static_sub_bySize w hw hL hR x0 a S
    (fun P => P.outside w x1 a F) (fun P => P.outside w x1 a G) hfm hgm hKf hKg hBf hBg

private theorem ok_sub' {h : ℕ} {F G : Spine (SKSharp.MovingPlacement.N h) → ℝ}
    (hF : ok F) (hG : ok G) : ok (fun P => F P - G P) := by
  obtain ⟨hFm, B, hB⟩ := hF
  obtain ⟨hGm, C, hC⟩ := hG
  constructor
  · intro S
    exact (hFm S).sub (hGm S)
  · refine ⟨B + C, fun P => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (hB P) (hC P))

private abbrev wS (d : MovingProbe f h) (q : Level) : SKSharp.MovingPlacement.Pay h :=
  fun e P => exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P *
    SKSharp.MovingPlacement.slope d q e P

private theorem outside_unfold (d : MovingProbe f h) (F : SKSharp.MovingPlacement.Pay h) :
    SKSharp.MovingPlacement.outside d F =
      d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 false) 0
        (fun P => P.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 true) 0 (F none)) +
      d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 false) 0 (F (some true)) +
      d.spine.outside (nativeScalarWeights (imageProfile x.D) x.D.s) (mark 0 true) 0 (F (some false)) :=
  rfl

private theorem exterior_eq (d : MovingProbe f h) (q : Level) :
    d.exterior q = SKSharp.MovingPlacement.outside d (wS d q) :=
  rfl

private theorem outside_sub_ok (d : MovingProbe f h)
    (F G : SKSharp.MovingPlacement.Pay h)
    (hF : ∀ e, ok (F e)) (hG : ∀ e, ok (G e)) :
    SKSharp.MovingPlacement.outside d (fun e P => F e P - G e P) =
      SKSharp.MovingPlacement.outside d F - SKSharp.MovingPlacement.outside d G := by
  have hs : x.D.s ∈ Set.Icc (0:ℝ) 1 :=
    ⟨x.D.floorRange.1.le, x.D.floorRange.2.trans (by norm_num)⟩
  have hw := nativeScalarWeights_bounded (imageProfile x.D) x.D.s hs
  have hL := nativeScalarWeights_left_measurable (imageProfile x.D) x.D.s
  have hR := nativeScalarWeights_right_measurable (imageProfile x.D) x.D.s
  have : IsFiniteMeasure (nativeScalarWeights (imageProfile x.D) x.D.s).free :=
    inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure (imageProfile x.D) x.D.s))
  have h1 := nested_piece (nativeScalarWeights (imageProfile x.D) x.D.s) hw hL hR
    (mark 0 false) (mark 0 true) 0 d.spine (F none) (G none) (hF none) (hG none)
  have h2 := static_piece (nativeScalarWeights (imageProfile x.D) x.D.s) hw hL hR
    (mark 0 false) 0 d.spine (F (some true)) (G (some true)) (hF _) (hG _)
  have h3 := static_piece (nativeScalarWeights (imageProfile x.D) x.D.s) hw hL hR
    (mark 0 true) 0 d.spine (F (some false)) (G (some false)) (hF _) (hG _)
  simp only [outside_unfold]
  rw [h1, h2, h3]
  ring

private theorem anchored_bound {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (A B : X → Bool)
    (t : ClockLevel) (inside : Bool) :
    ∃ Bs : ℝ, ∀ (S : Spine X) (q : ℝ), ‖anchoredExteriorSlope β μ A B t inside S q‖ ≤ Bs :=
  ⟨_, fun S q => anchoredExteriorSlope_bdd (B₀ := β) le_rfl (singleJetCaps β)
    (fun j => (uniformSpatialConstant_pos β j).le) μ A B t inside S q⟩

private theorem slope_meas (d : MovingProbe f h) (q : Level) (e : Option Bool) :
    SpineTestMeasurable (fun _ : Unit => fun P => SKSharp.MovingPlacement.slope d q e P) := by
  have hβ : siteScalarBeta x.D ≠ 0 := (Real.sqrt_pos.mpr f.hc.2.2.1).ne'
  exact (anchoredExteriorSlope_measurable (siteScalarBeta x.D) hβ (imageProfile x.D)
    (SKSharp.MovingPlacement.A d) (exteriorMarkerMask 0 e) (d.spine.cut 0) e.isSome).specialize
      (varianceMap x.D q)

private theorem ok_wS (d : MovingProbe f h) (q : Level) (e : Option Bool) :
    ok (wS d q e) := by
  obtain ⟨M, hM0, hM⟩ := exteriorPhysicalWeight_bdd x.D f.hc f.ht.1 d.G 0
  obtain ⟨Bs, hBs⟩ := anchored_bound (siteScalarBeta x.D) (imageProfile x.D)
    (SKSharp.MovingPlacement.A d) (exteriorMarkerMask 0 e) (d.spine.cut 0) e.isSome
  constructor
  · intro S
    exact ((exteriorPhysicalWeight_measurable (E := Unit) x.D f.hc f.ht.1 d.G 0 e) S).mul
      (slope_meas d q e S)
  · refine ⟨M * Bs, fun P => ?_⟩
    have h1 : |exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P| ≤ M := by
      have := hM e P
      rwa [Real.norm_eq_abs] at this
    have h2 : |SKSharp.MovingPlacement.slope d q e P| ≤ Bs := by
      have := hBs P (varianceMap x.D q)
      rwa [Real.norm_eq_abs] at this
    show |exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P *
      SKSharp.MovingPlacement.slope d q e P| ≤ M * Bs
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0

private theorem strict_injective (d : MovingProbe f h) (hs : d.strict) :
    Function.Injective d.v := by
  intro i j hij
  by_contra hne
  have hp : (List.ofFn d.v).Pairwise (· < ·) := hs
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (ne_of_lt (List.pairwise_ofFn.mp hp hlt)) hij
  · exact (ne_of_lt (List.pairwise_ofFn.mp hp hlt)) hij.symm

private theorem project_eq_sum (d : MovingProbe f h) (hs : d.strict) (y : Level) :
    SKSharp.MovingPlacement.project d y =
      ∑ i, (if y = d.v i then d.pair (d.v i) else 0) := by
  have hinj := strict_injective d hs
  unfold SKSharp.MovingPlacement.project
  by_cases hy : y ∈ Set.range d.v
  · obtain ⟨i0, rfl⟩ := hy
    simp only [Set.mem_range_self, ↓reduceIte]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hi
      have hne : d.v i0 ≠ d.v i := fun hh => hi (hinj hh).symm
      simp [hne]
    · intro hm
      exact absurd (Finset.mem_univ i0) hm
  · simp only [hy, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : y ≠ d.v i := fun hh => hy ⟨i, hh.symm⟩
    simp [hne]

private theorem measurable_project (d : MovingProbe f h) (hs : d.strict) :
    Measurable (SKSharp.MovingPlacement.project d) := by
  have hsum : SKSharp.MovingPlacement.project d =
      fun y => ∑ i, (if y = d.v i then d.pair (d.v i) else 0) :=
    funext (project_eq_sum d hs)
  rw [hsum]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact Measurable.ite (measurableSet_singleton (d.v i)) measurable_const measurable_const

private theorem project_bound (d : MovingProbe f h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Level, |SKSharp.MovingPlacement.project d y| ≤ M := by
  refine ⟨∑ i, |d.pair (d.v i)|, Finset.sum_nonneg (fun i _ => abs_nonneg _), fun y => ?_⟩
  unfold SKSharp.MovingPlacement.project
  split_ifs with hy
  · obtain ⟨i, rfl⟩ := hy
    exact Finset.single_le_sum (f := fun j => |d.pair (d.v j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  · rw [abs_zero]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

private theorem project_meas (d : MovingProbe f h) (hs : d.strict) (e : Option Bool) :
    SpineTestMeasurable
      (fun _ : Unit => fun P => SKSharp.MovingPlacement.project d
        (SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e P))) := by
  intro S
  obtain ⟨T, q, hq, he⟩ := S.plug_clockMeasurable
    (Prod.snd : Unit × SpineShape.clocks S → SpineShape.clocks S) measurable_snd
    (CompactTree.ClockMeasurable.const (exteriorLeaf 0 e))
  have hv1 : trialClockEquiv x.D f.hc 1 = 1 := by
    rw [trialClockEquiv_eq]
    exact f.hc.2.2.2.2.2.2.1
  have hφ1 : (trialClockEquiv x.D f.hc).symm 1 = 1 :=
    calc (trialClockEquiv x.D f.hc).symm 1
        = (trialClockEquiv x.D f.hc).symm (trialClockEquiv x.D f.hc 1) := by rw [hv1]
      _ = 1 := by simp
  have hlev : ∀ p : Unit × SpineShape.clocks S,
      SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e (S.realize p.2)) =
        (trialClockEquiv x.D f.hc).symm
          (CompactTree.sharedLevel (mark 0 false) (mark 0 true) (CompactShape.realize T (q p))) := by
    intro p
    have hp : (S.realize p.2).plug (exteriorLeaf 0 e) = CompactShape.realize T (q p) := he p
    unfold SKSharp.MovingPlacement.view SKSharp.MovingPlacement.level
    rw [CompactTree.retime_sharedLevel _ hφ1, hp]
  have hφm : Measurable (trialClockEquiv x.D f.hc).symm :=
    (trialClockEquiv x.D f.hc).symm.continuous.measurable
  let _ := SKSharp.Heat.CompactShape.clockBorel T
  have hcm := (SKSharp.Heat.CompactShape.continuous_sharedLevel
    (mark 0 false) (mark 0 true) T).measurable
  have hmeas : Measurable (fun p : Unit × SpineShape.clocks S =>
      SKSharp.MovingPlacement.level (SKSharp.MovingPlacement.view d e (S.realize p.2))) := by
    simp only [hlev]
    exact hφm.comp (hcm.comp hq)
  exact (measurable_project d hs).comp hmeas

private theorem ok_proj (d : MovingProbe f h) (hs : d.strict) (q : Level) (e : Option Bool) :
    ok (SKSharp.MovingPlacement.projected d q e) := by
  obtain ⟨M, hM0, hM⟩ := project_bound d
  obtain ⟨Bs, hBs⟩ := anchored_bound (siteScalarBeta x.D) (imageProfile x.D)
    (SKSharp.MovingPlacement.A d) (exteriorMarkerMask 0 e) (d.spine.cut 0) e.isSome
  constructor
  · intro S
    exact (project_meas d hs e S).mul (slope_meas d q e S)
  · refine ⟨M * Bs, fun P => ?_⟩
    have h2 : |SKSharp.MovingPlacement.slope d q e P| ≤ Bs := by
      have := hBs P (varianceMap x.D q)
      rwa [Real.norm_eq_abs] at this
    show |SKSharp.MovingPlacement.project d (SKSharp.MovingPlacement.level
      (SKSharp.MovingPlacement.view d e P)) * SKSharp.MovingPlacement.slope d q e P| ≤ M * Bs
    rw [abs_mul]
    exact mul_le_mul (hM _) h2 (abs_nonneg _) hM0

private theorem balance_of_canceled (d : MovingProbe f h) (k j : ℕ)
    (hc : SKSharp.MovingPlacement.canceled d j) :
    SKSharp.MovingPlacement.balance d k := by
  unfold SKSharp.MovingPlacement.balance
  intro hs a ha b hb
  have ha' := Set.mem_Ioo.mp ha
  have hb' := Set.mem_Ico.mp hb
  have hbI : b ∈ Ioo d.t (1:Level) := Set.mem_Ioo.mpr ⟨lt_of_lt_of_le ha'.1 hb'.1, hb'.2⟩
  have hca : SKSharp.MovingPlacement.outside d (SKSharp.MovingPlacement.projected d a) = 0 :=
    hc hs a ha
  have hcb : SKSharp.MovingPlacement.outside d (SKSharp.MovingPlacement.projected d b) = 0 :=
    hc hs b hbI
  have hchange : SKSharp.MovingPlacement.change d a b = fun e P =>
      (wS d b e P - SKSharp.MovingPlacement.projected d b e P) -
        (wS d a e P - SKSharp.MovingPlacement.projected d a e P) := by
    funext e P
    simp only [SKSharp.MovingPlacement.change, SKSharp.MovingPlacement.delta,
      SKSharp.MovingPlacement.projected, wS]
    ring
  have e1 : SKSharp.MovingPlacement.outside d (fun e P =>
      (wS d b e P - SKSharp.MovingPlacement.projected d b e P) -
        (wS d a e P - SKSharp.MovingPlacement.projected d a e P)) =
      SKSharp.MovingPlacement.outside d (fun e P =>
        wS d b e P - SKSharp.MovingPlacement.projected d b e P) -
      SKSharp.MovingPlacement.outside d (fun e P =>
        wS d a e P - SKSharp.MovingPlacement.projected d a e P) :=
    outside_sub_ok d (fun e P => wS d b e P - SKSharp.MovingPlacement.projected d b e P)
      (fun e P => wS d a e P - SKSharp.MovingPlacement.projected d a e P)
      (fun e => ok_sub' (ok_wS d b e) (ok_proj d hs b e))
      (fun e => ok_sub' (ok_wS d a e) (ok_proj d hs a e))
  have e2 : SKSharp.MovingPlacement.outside d (fun e P =>
        wS d b e P - SKSharp.MovingPlacement.projected d b e P) =
      SKSharp.MovingPlacement.outside d (wS d b) -
        SKSharp.MovingPlacement.outside d (SKSharp.MovingPlacement.projected d b) :=
    outside_sub_ok d (wS d b) (SKSharp.MovingPlacement.projected d b)
      (fun e => ok_wS d b e) (fun e => ok_proj d hs b e)
  have e3 : SKSharp.MovingPlacement.outside d (fun e P =>
        wS d a e P - SKSharp.MovingPlacement.projected d a e P) =
      SKSharp.MovingPlacement.outside d (wS d a) -
        SKSharp.MovingPlacement.outside d (SKSharp.MovingPlacement.projected d a) :=
    outside_sub_ok d (wS d a) (SKSharp.MovingPlacement.projected d a)
      (fun e => ok_wS d a e) (fun e => ok_proj d hs a e)
  rw [hchange, e1, e2, e3, hca, hcb, exterior_eq d b, exterior_eq d a]
  ring

end

public theorem MovingNamedBalance : SKSharp.MovingPlacement.MovingNamedBalanceStatement := by
  unfold SKSharp.MovingPlacement.MovingNamedBalanceStatement SKSharp.MovingAfter
  intro s j
  refine Filter.Eventually.of_forall (fun k => Filter.Eventually.of_forall (fun n => ?_))
  intro x f h d hF
  obtain ⟨_, hc⟩ := hF
  exact balance_of_canceled d k j hc

end SKSharp.Short.Proofs
