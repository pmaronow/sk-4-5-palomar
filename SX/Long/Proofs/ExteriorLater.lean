module
public import SX.Long.Statements.ExteriorMotion

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical

namespace SKSharp.Long.Proofs

open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.Cubic Cavity UpperFlank LongTwig
open SKSharp.Path SKSharp.Long.Exterior
open QuantitativePaper

private theorem productMoment_scale {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (c : ℝ) (G : (O → Configuration D.N) → ℝ) (I : Labels) (T : CompactTree (Name O)) :
    productMoment D ht (fun x => c * G x) I T = c * productMoment D ht G I T := by
  unfold productMoment
  rw [← CompactTree.namedEval_const_mul]
  congr 1
  funext w
  ring

private theorem pairMovement_scale {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (R : Route (Name O)) (i j : ℕ) (p p' : Level) (σ : Times) :
    pairMovement D ht Q a b (fun x => c * G x) R i j p p' σ =
      c * pairMovement D ht Q a b G R i j p p' σ := by
  by_cases h : StrictAt 0 (R.tree.retimeClocks σ) ∧
      StrictAt 0 (R.tree.retimeClocks (Function.update σ p p'))
  · simp [pairMovement, h, productMoment_scale]
    ring
  · simp [pairMovement, h]

public theorem ExteriorLater : SKSharp.Long.Exterior.LaterStatement := by
  intro d t hd hprior w hw hInt
  rcases hw with ⟨S, k, T, hFrame, r, s, hBoth⟩
  rcases hd with ⟨hsupport, hscale, hthermal, hscore, hcap⟩
  rcases hscale.pos with ⟨hM, hv, hH, hu, hDelta, hDefect⟩
  have hN : 2 ≤ d.D.N := by
    rw [d.size]
    exact Nat.succ_le_succ (Nat.succ_le_of_lt d.hm)
  have hn : 0 < d.D.N := lt_of_lt_of_le (by norm_num : 0 < 2) hN
  have ht0 : 0 ≤ t := le_trans (by norm_num) hscale.large
  let Q : CompactRow d.m := d.Q
  have hρ : d.D.ρ ∈ Ioo (0 : ℝ) 1 := d.ht
  have hab : a ≠ b := by decide
  have hRall : w.r ∈ w.f.all := (List.mem_filter.mp w.mem).1
  have hR : w.r ∈ routes 0 w.f.slots w.f.base := by
    simpa [Panel.all] using hRall
  have hFrame' : Placement.Frame w.r.tree w.f.pivot w.f.base (.inl a) (.inl b) S T := hFrame

  have hSlots : w.f.slots.length = 4 := by
    have hh := congrArg List.length w.f.comb.tags_eq
    rw [w.f.order] at hh
    simpa [marks] using hh
  have hBase : w.f.base.size = 6 := by
    simp [Panel.base, tree, SKSharp.Long.Exterior.history, SKSharp.Heat.Placement.comb_size]
  have hPanel : panelCap Q {w.f.i, w.f.j} w.r (T r) (T s) ≤ t := by
    have hp := panelCap_le Q ({w.f.i, w.f.j} : Labels) hR hFrame' r s
    have hp' : routePairCap Q 14 4 2 ≤ t := by simpa [Q, SKSharp.Long.Row.Q] using hcap.rect
    have hcard : ({w.f.i, w.f.j} : Labels).card = 2 := by simp [w.f.ne]
    rw [hBase, hSlots, hcard] at hp
    exact hp.trans hp'

  have hscoreBound :
      (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D) ≤ t / d.M := by
    simpa using hscore.2.2.2

  have hpay : Moving.payment 1 0 1
      (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D)
      (1 / d.M) ≤ (200 * t + 1) / d.M := by
    have hBM : (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D) * d.M ≤ t :=
      (le_div_iff₀ hM).mp hscoreBound
    have hMpos : 0 < d.M := hM
    have hBMm : d.M * (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D) ≤ t := by
      nlinarith [hBM]
    apply (le_div_iff₀ hMpos).2
    unfold Moving.payment
    rw [setIntegral_univ]
    field_simp [ne_of_gt hMpos]
    have hBMplain : d.M * (∫ q, Moving.scoreRate d.D q ∂freeMeasure d.D) ≤ t := by simpa using hBMm
    have h200 : (d.M * (∫ q, Moving.scoreRate d.D q ∂freeMeasure d.D)) * 200 ≤ t * 200 := by
      calc
        _ = 200 * (d.M * (∫ q, Moving.scoreRate d.D q ∂freeMeasure d.D)) := by ring
        _ ≤ 200 * t := mul_le_mul_of_nonneg_left hBMplain (by norm_num : (0 : ℝ) ≤ 200)
        _ = t * 200 := by ring
    calc
      _ = 1 + (d.M * (∫ q, Moving.scoreRate d.D q ∂freeMeasure d.D)) * 200 := by ring
      _ ≤ 1 + t * 200 := add_le_add_right h200 1
      _ = 200 * t + 1 := by ring

  have hpayNonneg : 0 ≤ Moving.payment 1 0 1
      (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D)
      (1 / d.M) := by
    unfold Moving.payment
    have hscoreNonneg : 0 ≤ ∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D := by
      exact integral_nonneg (fun q => by
        unfold Moving.scoreRate
        exact mul_nonneg (by norm_num) (Moving.energy_nonneg d.D q))
    positivity

  let χ : Measure Unit := Measure.dirac ()
  let Hfun : Unit → Point d.D → ℝ := fun _ _ => 1
  have hχ : χ.real Set.univ ≤ 1 := by simp [χ]
  have hWeight : Moving.Weight (law d.D) χ Hfun 1 0 := by
    exact (Moving.Cost.one (P := law d.D) (χ := χ) hχ).toWeight <|
      Filter.Eventually.of_forall fun x =>
        ⟨memLp_const _, Filter.Eventually.of_forall fun _ => zero_le_one,
          Filter.Eventually.of_forall fun _ => by norm_num⟩

  have hClipBound (z : LongList) (y : O → Configuration d.D.N) :
      |oldClip d z y / (2 * d.H)| ≤ 1 := by
    have hb := (hprior z).2.1 y
    have hden : 0 < 2 * d.H := by positivity
    rw [abs_div, abs_of_pos hden]
    exact (div_le_iff₀ hden).2 (by simpa using hb)

  have hpoint : ∀ z, Good d z → |w.shift d z| ≤
      (384 * d.H * t * (200 * t + 1)) / d.M := by
    intro z hz
    let g : Unit → (O → Configuration d.D.N) → ℝ := fun _ y => oldClip d z y / (2 * d.H)
    let endpoint : Unit → Level := fun _ => z.1
    let Ξ : Unit → Times := fun _ => w.f.clocks (bottom w.l z)
    have hEndpoint : Moving.Endpoint χ endpoint 1 := Or.inl ⟨z.1, rfl⟩
    have hLower := w.lower.2 z hz.1
    have hΞpivot : Ξ () w.f.pivot = w.l z := by simp [Ξ, Panel.clocks, bottom]
    have hPriorTest : PriorTest a b {side false, side true} (g ()) := by
      refine ⟨(hprior z).1.left, (hprior z).1.right, ?_⟩
      intro f g' hfg
      simp only [g]
      rw [(hprior z).1.supported f g' hfg]
    have hGnorm : ∀ y, ‖g () y‖ ≤ 1 := by
      intro y
      rw [Real.norm_eq_abs]
      exact hClipBound z y
    have hRaw : ∀ ω, |rawPrefixRead d.D ((comb (history w.f.old)).retimeClocks (Ξ ())) (g ()) ω| ≤ 1 := by
      intro ω
      simpa only [Real.norm_eq_abs] using
        rawPrefixRead_bound d.D ((comb (history w.f.old)).retimeClocks (Ξ ())) (g ()) hGnorm ω
    have hγ : ∀ᵐ x ∂χ,
        Ξ x w.f.pivot ≤ endpoint x ∧ (∀ q, endpoint x ≤ q → q ∈ (Set.univ : Set Level)) ∧
        PriorTest a b {side false, side true} (g x) ∧
        StronglyMeasurable[SKSharp.Path.past d.D (Ξ x w.f.pivot)] (Hfun x) ∧
        (∀ᵐ ω ∂law d.D,
          |rawPrefixRead d.D ((comb (history w.f.old)).retimeClocks (Ξ x)) (g x) ω| ≤ 1) := by
      filter_upwards with x
      refine ⟨?_, ?_, hPriorTest, stronglyMeasurable_const, ?_⟩
      · simpa [endpoint, hΞpivot] using hLower.2
      · intro q hq
        simp
      · filter_upwards with ω
        exact hRaw ω
    have hMeasG : ∀ y, Measurable (fun x : Unit => g x y) := fun _ => measurable_const
    have hMeasEndpoint : Measurable endpoint := measurable_const
    have hMeasXi : Measurable Ξ := measurable_const
    have hLate := pairMovement_later_price d.D hN d.hm hρ d.hc d.geo.mass hab w.f.comb hR hFrame' hBoth
      hWeight hχ (by norm_num : (1 : ℝ) ≤ 1) (by positivity : 0 < 1 / d.M) hEndpoint hγ
      (by norm_num : (0 : ℝ) ≤ 1) (fun _ _ => hClipBound z _) hMeasG hMeasEndpoint hMeasXi
      (fun q => q)
    have hMoveScale :
        integrateSlots (freeMeasure d.D)
          (pairMovement d.D hρ.1 Q a b (g ()) w.r w.f.i w.f.j w.f.pivot (endpoint ()))
          w.r.freeSlots (w.f.atPair (bottom w.l z)) =
          (1 / (2 * d.H)) * w.shift d z := by
      have hgEq : g () = fun y => (1 / (2 * d.H)) * oldClip d z y := by
        funext y
        simp only [g]
        ring
      have hFscale : (fun τ => pairMovement d.D hρ.1 Q a b
          (fun y => (1 / (2 * d.H)) * oldClip d z y) w.r w.f.i w.f.j w.f.pivot
          (endpoint ()) τ) =
          (fun τ => (1 / (2 * d.H)) * pairMovement d.D hρ.1 Q a b
            (oldClip d z) w.r w.f.i w.f.j w.f.pivot (endpoint ()) τ) := by
        funext τ
        exact pairMovement_scale d.D hρ.1 Q a b (1 / (2 * d.H)) (oldClip d z)
          w.r w.f.i w.f.j w.f.pivot (endpoint ()) τ
      change integrateSlots (freeMeasure d.D)
        (fun τ => pairMovement d.D hρ.1 Q a b (g ()) w.r w.f.i w.f.j w.f.pivot
          (endpoint ()) τ) w.r.freeSlots (w.f.atPair (bottom w.l z)) = _
      rw [hgEq, hFscale]
      unfold Job.shift movement
      rw [Placement.integrateSlots_factor (freeMeasure d.D) w.r.freeSlots
        (fun _ => 1 / (2 * d.H)) _ (by intros; rfl)]
    have hLatePoint :
        |integrateSlots (freeMeasure d.D)
          (pairMovement d.D hρ.1 Q a b (g ()) w.r w.f.i w.f.j w.f.pivot (endpoint ()))
          w.r.freeSlots (rootPanelAt 0 w.f.base (Ξ ()) (fun q => q))| ≤
          192 * panelCap Q {w.f.i, w.f.j} w.r (T r) (T s) *
            Moving.payment 1 0 1
              (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D)
              (1 / d.M) := by
      simpa [χ, g, endpoint, Ξ, Q, SKSharp.Long.Row.Q, Panel.base, tree] using hLate
    have htime : rootPanelAt 0 w.f.base (Ξ ()) (fun q => q) = w.f.atPair (bottom w.l z) := rfl
    rw [htime] at hLatePoint
    rw [hMoveScale] at hLatePoint
    have hden : 0 < 2 * d.H := by positivity
    have hscaled : |w.shift d z| / (2 * d.H) ≤
        192 * panelCap Q {w.f.i, w.f.j} w.r (T r) (T s) *
          Moving.payment 1 0 1
            (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D)
            (1 / d.M) := by
      have hAbs : |(1 / (2 * d.H)) * w.shift d z| = |w.shift d z| / (2 * d.H) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * d.H))]
        ring
      rw [← hAbs]
      exact hLatePoint
    have hscaled' := (div_le_iff₀ hden).mp hscaled
    have hcapNonneg := panelCap_nonneg Q {w.f.i, w.f.j} w.r (T r) (T s)
    have hinner : 192 * panelCap Q {w.f.i, w.f.j} w.r (T r) (T s) *
        Moving.payment 1 0 1
          (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D) (1 / d.M) ≤
        192 * t * ((200 * t + 1) / d.M) := by
      calc
        _ ≤ 192 * t * Moving.payment 1 0 1
            (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D) (1 / d.M) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPanel (by norm_num)) hpayNonneg
        _ ≤ 192 * t * ((200 * t + 1) / d.M) :=
          mul_le_mul_of_nonneg_left hpay (mul_nonneg (by norm_num) ht0)
    have hpoint' : |w.shift d z| ≤ (384 * d.H * t * (200 * t + 1)) / d.M := by
      have h2H : 0 ≤ 2 * d.H := by positivity
      have hmult := mul_le_mul_of_nonneg_right hinner h2H
      calc
        |w.shift d z| ≤ 2 * d.H * (192 * t * ((200 * t + 1) / d.M)) := by
          calc
            _ ≤ (192 * panelCap Q {w.f.i, w.f.j} w.r (T r) (T s) *
                Moving.payment 1 0 1
                  (∫ q in (Set.univ : Set Level), Moving.scoreRate d.D q ∂freeMeasure d.D) (1 / d.M)) *
                (2 * d.H) := hscaled'
            _ ≤ (192 * t * ((200 * t + 1) / d.M)) * (2 * d.H) := hmult
            _ = 2 * d.H * (192 * t * ((200 * t + 1) / d.M)) := by ring
        _ = (384 * d.H * t * (200 * t + 1)) / d.M := by ring
    exact hpoint'

  have htLarge : 160000 ≤ t := by
    have hle : (160000 : ℝ) ≤ 10^12 := by norm_num
    exact hle.trans hscale.large
  have htOne : 1 ≤ t := le_trans (by norm_num) htLarge
  have hnum : 768 * t * (200 * t + 1) ≤ t ^ 4 := by
    have hlin : 768 * (200 * t + 1) ≤ 160000 * t := by nlinarith [htOne]
    have hsq : 160000 * t ≤ t ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ t - 160000 by linarith) (show 0 ≤ t by linarith)]
    have hcube : t ^ 2 ≤ t ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t - 1 by linarith)]
    have hquartic : t ^ 3 ≤ t ^ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ t ^ 3 by positivity) (show 0 ≤ t - 1 by linarith)]
    nlinarith

  have hcost : d.H / d.M ≤ cost d := by
    have hsPos : 0 < d.D.s := d.D.floorRange.1
    have hterm1 : 0 ≤ d.H ^ 2 * paddedDefect d.D := mul_nonneg (sq_nonneg _) hDefect
    have hterm2 : 0 ≤ d.H ^ 2 / (d.M * d.D.s) := by positivity
    have hterm4 : 0 ≤ d.H / (d.M * d.v) *
        (d.v + d.Δ + uScale d + Real.sqrt (d.H / uScale d)) := by positivity
    unfold cost
    linarith

  have hKnonneg : 0 ≤ (384 * d.H * t * (200 * t + 1)) / d.M := by positivity
  have hMass : d.π.real Set.univ ≤ 2 := by
    have hvle : d.v ≤ 1 := by simpa [SKSharp.Long.Row.v] using d.geo.scales.2.2
    exact (hsupport.mass.trans (by nlinarith [hvle]))
  have hFinite : IsFiniteMeasure d.π := hsupport.finite
  have hIntegral : (∫ z, |w.shift d z| ∂d.π) ≤
      (384 * d.H * t * (200 * t + 1) / d.M) * d.π.real Set.univ := by
    calc
      _ ≤ ∫ z, (384 * d.H * t * (200 * t + 1) / d.M) ∂d.π := by
        apply integral_mono_ae (hInt.abs) (integrable_const _)
        filter_upwards [hsupport.good] with z hz
        exact hpoint z hz
      _ = (384 * d.H * t * (200 * t + 1) / d.M) * d.π.real Set.univ := by
        simp [Measure.real]
        ring
  have hIntegral' : (∫ z, |w.shift d z| ∂d.π) ≤
      768 * d.H * t * (200 * t + 1) / d.M := by
    calc
      _ ≤ (384 * d.H * t * (200 * t + 1) / d.M) * d.π.real Set.univ := hIntegral
      _ ≤ (384 * d.H * t * (200 * t + 1) / d.M) * 2 :=
        mul_le_mul_of_nonneg_left hMass hKnonneg
      _ = 768 * d.H * t * (200 * t + 1) / d.M := by ring
  have hFinal : 768 * d.H * t * (200 * t + 1) / d.M ≤ t ^ 4 * cost d := by
    have hHdiv : 0 ≤ d.H / d.M := by positivity
    calc
      _ = (768 * t * (200 * t + 1)) * (d.H / d.M) := by ring
      _ ≤ t ^ 4 * cost d := mul_le_mul hnum hcost (by positivity) (by positivity)
  exact ⟨hInt, hIntegral'.trans hFinal⟩

end SKSharp.Long.Proofs
