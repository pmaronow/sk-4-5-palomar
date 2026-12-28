module
public import SKUpper.Route.Marked.ThirdNativeQuadraticTape
public import SKUpper.Route.Marked.ThirdNativeQuadraticEnvelope
public import SKUpper.Route.Marked.ThirdNativeQuadraticRoster
public import SKUpper.MarkedAdapters.ActualMarkedHeatV4
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

open SKUpper.Route.RestorationSlopeExterior (packetValue)
open SKUpper.Route.RestorationNative (Protection)
open private SKUpper.incidentHalf_bound from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def quadraticThirdConstant (β : ℝ) : ℝ :=
  (β^2+1)^3 * ((3 * 2048^3) * (12 * terminalEnvelopeConstant 6))

theorem quadraticThirdConstant_pos (β : ℝ) : 0 < quadraticThirdConstant β := by
  unfold quadraticThirdConstant terminalEnvelopeConstant
  positivity

private theorem prefactor_abs_le (D : Trial) (paired : Bool) :
    |sourcePrefactor D paired| ≤ (D.β^2+1)^2 := by
  have hN : (1:ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hh : (if paired then ((D.N:ℝ)-1)/D.N else 1) ∈ Icc (0:ℝ) 1 := by
    split_ifs
    · exact ⟨div_nonneg (sub_nonneg.mpr hN) (by positivity),
        (div_le_one (zero_lt_one.trans_le hN)).2 (by linarith)⟩
    · exact ⟨zero_le_one,le_rfl⟩
  rw [sourcePrefactor,abs_mul,abs_of_nonneg hh.1,abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ incidentVariance D ^ 2 / 8 := mul_le_of_le_one_right (by positivity) hh.2
    _ ≤ |incidentVariance D / 2| ^ 2 := by rw [sq_abs]; nlinarith only [sq_nonneg (incidentVariance D)]
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (incidentHalf_bound D D.β rfl) _

private theorem cappedQuadraticCost {D : Trial} (v : ℝ) (p q : Level)
    (r : Fin 6 → ℝ) (z : Fin 3 → Level) {M : ℝ} (hM : 1 ≤ M) (hcube : ∀ y, cube D y ≤ M)
    {clip a₁ a₂ a₃ C : ℝ} (hc : 0 ≤ clip) (ha₁ : a₁ ∈ Icc 0 1) (ha₂ : a₂ ∈ Icc 0 1)
    (ha₃ : a₃ ∈ Icc 0 1) (hC : |C| ≤ 6)
    (roster : TapeNoActiveTop D r → a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 →
      ∃ o : Fin 3 → Fin 2 ⊕ Fin 6,
        (∀ i, z i = Sum.elim (![p,q] : Fin 2 → Level) (fun j => freeQuantile D (r j)) (o i)) ∧
        (∀ i j, o i = Sum.inr j → r j ∈ activeRanks D)) :
    |(a₁*a₂*C)*a₃| *
      (restoredScalarCost D (z 2) * (clip * restoredCubeRoots D (z 0) (z 1) (z 2))) ≤
    tapeTopExtension D ((6*clip)*M^3) (fun r => (6*clip)*terminalEnvelope D v p q r) r := by
  let F := restoredScalarCost D (z 2) * restoredCubeRoots D (z 0) (z 1) (z 2)
  have hF : 0 ≤ F := mul_nonneg (restoredScalarCost_nonneg D _) (restoredCubeRoots_nonneg D _ _ _)
  have cap : |(a₁*a₂*C)*a₃| ≤ 6 := by
    rw [abs_mul,abs_of_nonneg ha₃.1,abs_mul,abs_of_nonneg (mul_nonneg ha₁.1 ha₂.1)]
    apply (mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha₁.1 ha₂.1) (abs_nonneg _)) ha₃.2).trans
    apply (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hC
    exact (mul_le_of_le_one_right ha₁.1 ha₂.2).trans ha₁.2
  have applyBound (f : ℝ) (hf : F ≤ f) :
      |(a₁*a₂*C)*a₃| *
        (restoredScalarCost D (z 2) * (clip * restoredCubeRoots D (z 0) (z 1) (z 2))) ≤ (6*clip)*f := by
    calc
      _ = |(a₁*a₂*C)*a₃| * (clip * F) := by dsimp only [F]; ring
      _ ≤ 6 * (clip * F) := mul_le_mul_of_nonneg_right cap (mul_nonneg hc hF)
      _ ≤ 6 * (clip * f) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hc) (by norm_num)
      _ = _ := by ring
  by_cases top : TapeNoActiveTop D r
  · simp only [tapeTopExtension,ite_eq_left top]
    have hpos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hc)
      (terminalEnvelope_nonneg D v p q r)
    by_cases e₁ : a₁ = 0
    · simpa only [e₁,zero_mul,abs_zero] using hpos
    by_cases e₂ : a₂ = 0
    · simpa only [e₂,mul_zero,zero_mul,abs_zero] using hpos
    by_cases e₃ : a₃ = 0
    · simpa only [e₃,mul_zero,zero_mul,abs_zero] using hpos
    obtain ⟨o,ho,hlegal⟩ := roster top e₁ e₂ e₃
    exact applyBound _ (quadratic_terminalEnvelope p q v r z o ho hlegal)
  · simp only [tapeTopExtension,ite_eq_right top]
    apply applyBound
    exact (mul_le_of_le_one_left (restoredCubeRoots_nonneg D _ _ _) (min_le_left _ _)).trans
      (restoredCubeRoots_le_of_bound hM hcube _ _ _)

set_option backward.isDefEq.respectTransparency true in
private theorem fixedEnvelope_measurable (D : Trial) (v : ℝ) (p q : Level) (hρ : 0 < D.ρ)
    (hMap : Measurable (varianceMap D)) :
    Measurable (terminalEnvelope (n := 6) D v p q) := by
  let E : (Level × Level) × (Fin 6 → ℝ) → ℝ :=
    fun u => terminalEnvelope D v u.1.1 u.1.2 u.2
  let F : (Fin 6 → ℝ) → (Level × Level) × (Fin 6 → ℝ) := fun r => ((p,q),r)
  have he : Measurable E := terminalEnvelope_measurable D v (n := 6) hρ hMap
  have hf₁ : Measurable (fun _ : Fin 6 → ℝ => (p,q)) := measurable_const
  have hf₂ : Measurable (fun r : Fin 6 → ℝ => r) := measurable_id
  have hf : Measurable F := hf₁.prodMk hf₂
  exact Measurable.comp (f := F) (g := E) he hf

theorem quadraticPacket_third_price {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (scalar : RestoredScalarBoundsOn D)
    (endpoint : PhysicalSourceEndpointStatement) {Δ v a : ℝ} (budget : UniformBudgetOn D Δ v a)
    (ha : 0 ≤ a) (htop : freeMeasure D {1} = 0) (hMap : Measurable (varianceMap D)) (A : SourceChoices D)
    (geo : ∀ k (H : HistoryTree k), 0 < k → CanonicalAppendGeometry (A k H))
    {k : ℕ} (C : ConnectedAppends D k) (hk : k ≤ 12)
    (l r : Fin k) (protect : Protection k) (paired : Bool) (p q : Level)
    (base : ∀ ranks : Fin 6 → ℝ, NativeRankState D p q ranks ∅ 1 C.base)
    {rate : ℝ} (hRate : 0 ≤ rate) (hClip : restoredClipCost D protect ≤ 2 * rate) :
    |packetValue D A C l r protect 1 true paired| ≤ quadraticThirdConstant D.β * rate *
      (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a) := by
  let price := cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a
  let T : (Fin 6 → ℝ) → ℝ := terminalEnvelope D v p q
  let clip := restoredClipCost D protect
  have hclip₀ : 0 ≤ clip := restoredClipCost_nonneg D protect
  have hscale : 0 ≤ 6*clip := mul_nonneg (by norm_num) hclip₀
  have hT : Measurable T := fixedEnvelope_measurable D v p q budget.time_pos hMap
  have hTn (s : Fin 6 → ℝ) : 0 ≤ T s := terminalEnvelope_nonneg D v p q s
  obtain ⟨BT,hBT⟩ := terminalEnvelope_bounded D v p q 6 budget.time_pos
  obtain ⟨M,hM,hcube⟩ := cube_uniform_bound D budget.time_pos
  let g₀ : (Fin 6 → ℝ) → ℝ := fun s => (6*clip) * T s
  let B := (6*clip) * M^3
  let g := tapeTopExtension D B g₀
  have gm : Measurable g := tapeTopExtension_measurable B (measurable_const.mul hT)
  have gn (s) : 0 ≤ g s := by
    by_cases h : TapeNoActiveTop D s
    · simp only [g,tapeTopExtension,ite_eq_left h]
      exact mul_nonneg hscale (hTn _)
    · simp only [g,tapeTopExtension,ite_eq_right h]
      exact mul_nonneg hscale (pow_nonneg (zero_le_one.trans hM) _)
  have gb (s) : g s ≤ max ((6*clip)*BT) B := by
    by_cases h : TapeNoActiveTop D s
    · simp only [g,tapeTopExtension,ite_eq_left h]
      exact (mul_le_mul_of_nonneg_left (hBT _) hscale).trans (le_max_left _ _)
    · simp only [g,tapeTopExtension,ite_eq_right h]
      exact le_max_right _ _
  have hprice :
      ∀ u, occupiedMove D C.base.skeleton u →
      ∀ v', occupiedMove D (u.apply C.first).after.skeleton v' →
      ∀ w, occupiedMove D (C.summand u v').history.skeleton w →
      let X := C.summand u v'
      let W := w.apply (A X.arity X.history)
      let z := pairMeet W.after.original (W.first,W.second)
      |(moveCDF D C.base.skeleton u * moveCDF D (u.apply C.first).after.skeleton v' *
        scalarSourceCumulant D X l r) * moveCDF D X.history.skeleton w| *
        (restoredScalarCost D z * (clip * restoredCubeRoots D
          (pairMeet X.history.original X.first) (pairMeet X.history.original X.second) z)) ≤
        g (quadraticRankTape (moveRankPair u) (moveRankPair v') (moveRankPair w)) := by
    intro u hu v' hv w hw X W z
    let R := quadraticRankTape (moveRankPair u) (moveRankPair v') (moveRankPair w)
    let z₀ := pairMeet X.history.original X.first
    let z₁ := pairMeet X.history.original X.second
    let levels : Fin 3 → Level := ![z₀,z₁,z]
    have cu := moveCDF_unit D C.base.skeleton u
    have cv := moveCDF_unit D (u.apply C.first).after.skeleton v'
    have cw := moveCDF_unit D X.history.skeleton w
    have hS := activeScalarCumulant_abs_le_sixV3 Marked.normalizedRowLawsV3.1
      Marked.trialVarianceTransportV4 dom X l r
    have paid (top : TapeNoActiveTop D R) (eu : moveCDF D C.base.skeleton u ≠ 0)
        (ev : moveCDF D (u.apply C.first).after.skeleton v' ≠ 0)
        (ew : moveCDF D X.history.skeleton w ≠ 0) :
        ∃ o : Fin 3 → Fin 2 ⊕ Fin 6,
          (∀ i, levels i = Sum.elim (![p,q] : Fin 2 → Level) (fun j => freeQuantile D (R j)) (o i)) ∧
          (∀ i j, o i = Sum.inr j → R j ∈ activeRanks D) :=
      quadraticWithin_roster C.first C.firstGeometry (Fin.pos l)
        u hu eu (C.second u) (C.secondGeometry u) v' hv ev
        (A X.arity X.history) (geo _ _ (Fin.pos X.first.1)) w hw ew top (base R)
    exact cappedQuadraticCost v p q R levels hM hcube hclip₀ cu cv cw hS paid
  have h := quadraticPacket_tape_bound dom scalar endpoint A C hk l r protect paired g gm gn gb hprice
  rw [integral_congr_ae (tapeTopExtension_ae_eq htop B g₀)] at h
  have hI := (budget.terminalEnvelope_integral_le ha p q 6).2
  change (∫ s, T s ∂tapeLaw D 6) ≤ terminalEnvelopeConstant 6 * price at hI
  have hTIn : 0 ≤ ∫ s, T s ∂tapeLaw D 6 := integral_nonneg hTn
  have hPriceN : 0 ≤ terminalEnvelopeConstant 6 * price := hTIn.trans hI
  have hBound : (∫ t, g₀ t ∂tapeLaw D 6) ≤ (12*rate) * (terminalEnvelopeConstant 6 * price) := by
    rw [show (∫ t, g₀ t ∂tapeLaw D 6) = 6*clip * ∫ t, T t ∂tapeLaw D 6 from integral_const_mul _ _]
    exact (mul_le_mul_of_nonneg_left hI hscale).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hClip]) hPriceN)
  have Cpos : 0 ≤ (3 * 2048^3 : ℝ) * (12*rate * (terminalEnvelopeConstant 6 * price)) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hRate) hPriceN)
  refine h.trans ?_
  calc
    _ ≤ |sourcePrefactor D paired| * (|incidentVariance D / 2| *
        ((3*2048^3) * ((12*rate)*(terminalEnvelopeConstant 6 * price)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hBound (by norm_num)) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ (D.β^2+1)^2 * ((D.β^2+1) * ((3*2048^3)*((12*rate)*(terminalEnvelopeConstant 6*price)))) := by
      apply mul_le_mul (prefactor_abs_le D paired)
        (mul_le_mul_of_nonneg_right (incidentHalf_bound D D.β rfl) Cpos)
        (mul_nonneg (abs_nonneg _) Cpos) (by positivity)
    _ = _ := by simp only [quadraticThirdConstant,price]; ring

end SKUpper.Route.MarkedHeat.ThirdNative
