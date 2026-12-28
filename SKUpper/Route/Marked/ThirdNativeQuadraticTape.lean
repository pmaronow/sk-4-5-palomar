module
public import SKUpper.Route.Marked.ThirdNativeQuadraticLastOverlay
public import SKUpper.Route.Marked.ThirdNativeRankTape

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

open SKUpper.Route.RestorationSlopeExterior (factorSlope term packetValue)
open SKUpper.Route.RestorationNative (Protection)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem bounded_tape_section {D : Trial} {n : ℕ}
    (g : (Fin (n+2) → ℝ) → ℝ) (gm : Measurable g) (gn : ∀ r, 0 ≤ g r)
    {M : ℝ} (bound : ∀ r, g r ≤ M) :
    let J := fun r : ℝ × ℝ => ∫ t, g (prependPair r t) ∂tapeLaw D n
    Measurable J ∧ (∀ r, 0 ≤ J r) ∧ (∀ r, J r ≤ (tapeLaw D n).real Set.univ * M) ∧
      (∫ r, J r ∂(overlayRanks D).prod (overlayRanks D)) = ∫ t, g t ∂tapeLaw D (n+2) := by
  intro J
  let μ := tapeLaw D n
  have hm := gm.comp (prependPair_measurable n)
  have Jn (r : ℝ × ℝ) : 0 ≤ J r := integral_nonneg fun t => gn _
  have Jb (r : ℝ × ℝ) : J r ≤ μ.real univ * M := calc
    _ ≤ ∫ _ : Fin n → ℝ, M ∂μ := integral_mono
      (bounded_integrable μ (hm.comp measurable_prodMk_left) (fun t => gn _) (fun t => bound _))
      (integrable_const M) (fun t => bound _)
    _ = _ := by rw [integral_const,smul_eq_mul]
  exact ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, Jn, Jb,
    (integrate_tape_pair g (bounded_integrable _ gm gn bound)).symm⟩

theorem quadraticPacket_tape_bound {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (scalar : RestoredScalarBoundsOn D)
    (endpoint : PhysicalSourceEndpointStatement) (A : SourceChoices D) {k : ℕ} (C : ConnectedAppends D k)
    (hk : k ≤ 12) (l r : Fin k) (protect : Protection k) (paired : Bool)
    (g : (Fin 6 → ℝ) → ℝ) (gm : Measurable g) (gn : ∀ t, 0 ≤ g t) {M : ℝ}
    (bound : ∀ t, g t ≤ M)
    (hprice : ∀ u, occupiedMove D C.base.skeleton u →
      ∀ v, occupiedMove D (u.apply C.first).after.skeleton v →
      ∀ w, occupiedMove D (C.summand u v).history.skeleton w →
      let X := C.summand u v
      let B := w.apply (A X.arity X.history)
      let z := pairMeet B.after.original (B.first,B.second)
      |(moveCDF D C.base.skeleton u * moveCDF D (u.apply C.first).after.skeleton v *
        scalarSourceCumulant D X l r) * moveCDF D X.history.skeleton w| *
        (restoredScalarCost D z * (restoredClipCost D protect *
          restoredCubeRoots D (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) z)) ≤
        g (prependPair (moveRankPair u) (prependPair (moveRankPair v) (prependPair (moveRankPair w) Fin.elim0)))) :
    |packetValue D A C l r protect 1 true paired| ≤
      |sourcePrefactor D paired| * (|incidentVariance D / 2| *
      ((3 * 2048^3) * ∫ t, g t ∂tapeLaw D 6)) := by
  let σ := (overlayRanks D).prod (overlayRanks D)
  let J := fun t : ℝ × ℝ => ∫ x, g (prependPair t x) ∂tapeLaw D 4
  obtain ⟨jm,jn,jb,jI⟩ := bounded_tape_section (D := D) (n := 4) g gm gn bound
  let L := |incidentVariance D / 2| * (3 * 2048)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have h1 (u : C.FirstChoice) (hu : occupiedMove D C.base.skeleton u) :
      |moveCDF D C.base.skeleton u * withinMoveIntegral (D := D) (u.apply C.first).after
        (fun v => term D A l r protect 1 true (C.summand u v))| ≤ 2048 * L * J (moveRankPair u) := by
    let t := moveRankPair u
    let gu : (Fin 4 → ℝ) → ℝ := fun x => g (prependPair t x)
    have gum : Measurable gu := gm.comp ((prependPair_measurable 4).comp measurable_prodMk_left)
    obtain ⟨km,kn,kb,kI⟩ := bounded_tape_section (D := D) (n := 2) gu gum (fun x => gn _) (fun x => bound _)
    let H := (u.apply C.first).after
    let I := fun r : ℝ × ℝ => ∫ x, gu (prependPair r x) ∂tapeLaw D 2
    have huArity : (u.apply C.first).arity ≤ 16 := by
      have h := (Marked.addressedAppend_arity_bounds (u.apply C.first)).2
      omega
    rw [← withinMoveIntegral_const_mulV4,show 2048 * L * J t = 2048 * (∫ x, L * I x ∂σ) by
      rw [integral_const_mul,kI]; exact mul_assoc _ _ _]
    apply within_integral_overlay H huArity _ (fun x => L * I x) (measurable_const.mul km)
      (fun x => mul_nonneg hL (kn x))
      (fun x => mul_le_mul_of_nonneg_left (kb x) hL)
    intro v hv
    let X := C.summand u v
    have hxArity : X.arity ≤ 16 := by
      have h := (Marked.addressedAppend_arity_bounds (u.apply C.first)).2
      have h' := (Marked.addressedAppend_arity_bounds (v.apply (C.second u))).2
      change (v.apply (C.second u)).arity ≤ 16
      omega
    have ha : X.first.1 ≠ X.first.2 := (v.apply (C.second u)).keep.spin_injective.ne (u.apply C.first).distinct
    have hb : X.second.1 ≠ X.second.2 := (v.apply (C.second u)).distinct
    let W := moveCDF D C.base.skeleton u * moveCDF D H.skeleton v * scalarSourceCumulant D X l r
    let q := moveRankPair v
    let guv : (Fin 2 → ℝ) → ℝ := fun x => gu (prependPair q x)
    have guvm : Measurable guv := gum.comp ((prependPair_measurable 2).comp measurable_prodMk_left)
    let g' : ℝ × ℝ → ℝ := fun x => guv (prependPair x Fin.elim0)
    have g'm : Measurable g' := guvm.comp ((prependPair_measurable 0).comp (measurable_id.prodMk measurable_const))
    have g'I : (∫ y, g' y ∂σ) = I q := by
      rw [show I q = ∫ y, guv y ∂tapeLaw D 2 from rfl,
        integrate_tape_pair (n := 0) guv (bounded_integrable _ guvm (fun x => gn _) (fun x => bound _))]
      simp only [tape_integral_nil,g',σ]
    have he := factorSlope_last_overlay dom scalar endpoint A protect X ha hb hxArity W g' g'm (fun x => gn _)
      (fun x => bound _) (fun w hw => hprice u hu v hv w hw)
    calc
      _ = |W * factorSlope D A protect 1 true X| := by
        unfold term
        dsimp [W,X,H]
        congr 1
        ring
      _ ≤ _ := he.trans_eq (by rw [g'I]; dsimp [L]; ring)
  unfold packetValue ConnectedAppends.integral
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h2 := within_integral_overlay C.base (by omega) _ (fun t => (2048 * L) * J t) (measurable_const.mul jm)
    (fun t => mul_nonneg (mul_nonneg (by norm_num) hL) (jn t))
    (fun t => mul_le_mul_of_nonneg_left (jb t) (mul_nonneg (by norm_num) hL)) h1
  refine h2.trans_eq ?_
  rw [integral_const_mul,jI]
  dsimp [L]
  ring

end SKUpper.Route.MarkedHeat.ThirdNative
