module
public import UActualRawCubePrice

@[expose] public section

open Set MeasureTheory SKUpper SKUpper.Route SKSharp.RawTape
open scoped BigOperators Classical

namespace SKSharp.ActualRestoration
noncomputable section

open MarkedHeat.ThirdNative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem tapeSection_bound {D : Trial} {n : ℕ}
    (g : (Fin (n+2) → ℝ) → ℝ) (gm : Measurable g) (gn : ∀ r, 0 ≤ g r)
    {M : ℝ} (bound : ∀ r, g r ≤ M) :
    let J := fun r : ℝ × ℝ => ∫ t, g (prependPair r t) ∂tapeLaw D n
    Measurable J ∧ (∀ r, 0 ≤ J r) ∧ (∀ r, J r ≤ (tapeLaw D n).real univ * M) ∧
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

theorem connectedPrefix_tape_bound {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (hk : k ≤ 14) (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    (g : (Fin 4 → ℝ) → ℝ) (gm : Measurable g) (gn : ∀ r, 0 ≤ g r)
    {M : ℝ} (gb : ∀ r, g r ≤ M)
    (hPrice : ∀ u, occupiedMove D A.base.skeleton u →
      ∀ v, occupiedMove D (u.apply A.first).after.skeleton v →
      |(moveCDF D A.base.skeleton u * moveCDF D (u.apply A.first).after.skeleton v) * F u v| ≤
      g (prependPair (moveRankPair u) (prependPair (moveRankPair v) Fin.elim0))) :
    |A.integral F| ≤ (2048:ℝ)^2 * ∫ r, g r ∂tapeLaw D 4 := by
  let σ := (overlayRanks D).prod (overlayRanks D)
  let J := fun t : ℝ × ℝ => ∫ x, g (prependPair t x) ∂tapeLaw D 2
  obtain ⟨jm,jn,jb,jI⟩ := tapeSection_bound (D := D) (n := 2) g gm gn gb
  have hInner (u : A.FirstChoice) (hu : occupiedMove D A.base.skeleton u) :
      |moveCDF D A.base.skeleton u * withinMoveIntegral (D := D) (u.apply A.first).after (F u)| ≤
        2048 * J (moveRankPair u) := by
    let U := u.apply A.first
    let t := moveRankPair u
    let g' : ℝ × ℝ → ℝ := fun x => g (prependPair t (prependPair x Fin.elim0))
    have gm' : Measurable g' := gm.comp ((prependPair_measurable 2).comp
      (measurable_const.prodMk ((prependPair_measurable 0).comp (measurable_id.prodMk measurable_const))))
    have hI : (∫ x, g' x ∂σ) = J t := by
      change _ = ∫ x, g (prependPair t x) ∂tapeLaw D 2
      rw [integrate_tape_pair (n := 0) (fun x => g (prependPair t x))
        (bounded_integrable _ ((gm.comp (prependPair_measurable 2)).comp measurable_prodMk_left)
          (fun x => gn _) (fun x => gb _))]
      simp only [tape_integral_nil,g',σ]
    have hArity : U.arity ≤ 16 := (Marked.addressedAppend_arity_bounds U).2.trans (by omega)
    rw [← withinMoveIntegral_const_mulV4,← hI]
    apply within_integral_overlay U.after hArity _ g' gm' (fun x => gn _) (fun x => gb _)
    intro v hv
    simpa only [mul_left_comm,mul_assoc,g',t,U] using hPrice u hu v hv
  have hOut := within_integral_overlay A.base (hk.trans (by norm_num)) _
    (fun t => 2048*J t) (measurable_const.mul jm)
    (fun t => mul_nonneg (by norm_num) (jn t))
    (fun t => mul_le_mul_of_nonneg_left (jb t) (by norm_num)) hInner
  refine hOut.trans_eq ?_
  rw [integral_const_mul,jI]
  ring

def spliceTapeEquiv :
    ((Fin 4 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ (Fin 6 → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 2 => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) finSumFinEquiv)

def spliceTape (before : Fin 4 → ℝ) (after : Fin 2 → ℝ) : Fin 6 → ℝ :=
  spliceTapeEquiv (before,after)

theorem spliceTape_measurable : Measurable (Function.uncurry spliceTape) :=
  spliceTapeEquiv.measurable

theorem splice_prepend (a b : ℝ × ℝ) (t : Fin 2 → ℝ) :
    spliceTape (prependPair a (prependPair b Fin.elim0)) t = prependPair a (prependPair b t) := by
  rw [prependPair_cons,prependPair_cons,prependPair_cons,prependPair_cons]
  funext i
  fin_cases i <;> rfl

theorem spliceTape_integral (D : Trial) (f : (Fin 6 → ℝ) → ℝ)
    (hm : Measurable f) (h₀ : ∀ r, 0 ≤ f r) {B : ℝ} (hB : ∀ r, f r ≤ B) :
    (∫ r, ∫ w, f (spliceTape r w) ∂tapeLaw D 2 ∂tapeLaw D 4) = ∫ r, f r ∂tapeLaw D 6 := by
  have mp : MeasurePreserving spliceTapeEquiv ((tapeLaw D 4).prod (tapeLaw D 2)) (tapeLaw D 6) :=
    (measurePreserving_piCongrLeft (fun _ : Fin 6 => overlayRanks D)
      (finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin 6)).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 4 ⊕ Fin 2 => overlayRanks D))
  rw [← mp.integral_comp' f]
  have hi := bounded_integrable (tapeLaw D 6) hm h₀ hB
  exact (integral_prod _ ((mp.integrable_comp_emb spliceTapeEquiv.measurableEmbedding).mpr hi)).symm

end
end SKSharp.ActualRestoration
