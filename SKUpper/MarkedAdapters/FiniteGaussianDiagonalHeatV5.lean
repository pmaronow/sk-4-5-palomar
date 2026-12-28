module
public import SKUpper.MarkedAdapters.FiniteGaussianSpinFamilySmoothV4
import all SKUpper.MarkedAdapters.FiniteGaussianSpinFamilySmoothV4
import all SKUpper.MarkedAdapters.FiniteGaussianLogWeightJetsV4
import all SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy FiniteCascadeGenealogy
open scoped ContDiff Classical

set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

open private measurable_iteratedDeriv_slice from SKUpper.MarkedAdapters.FiniteGaussianSpinFamilySmoothV4
open private contDiffOn_referenceLogDensityV4 from SKUpper.MarkedAdapters.FiniteGaussianLogWeightJetsV4
open private measurable_terminalSamplesV4 from SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4

section Product

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]

private abbrev FlatNoise (I J : Type) [Fintype I] [Fintype J] {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)

private abbrev FlatRecord (S I J : Type) [Fintype I] [Fintype J] {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FlatNoise I J T × TerminalSpins S T

private theorem finiteGaussianLineDerivative (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ ∞ (fun t => L t j) U)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (B : ℝ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C) {t : ℝ} (ht : t ∈ Ioo l u) :
    let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=S) (I:=I) (J:=J) T
    let F := fun v (p : FlatRecord S I J T) =>
      Real.exp (finiteGaussianFlatLogWeightV4 V a (L v) s T (B v) p) * P (terminalSamplesV4 T p.2)
    Integrable (fun p => deriv (fun v => F v p) t) μ ∧
      HasDerivAt (fun v => finiteGaussianSpinNumeratorV4 V a (L v) s T (B v) P)
        (∫ p, deriv (fun v => F v p) t ∂μ) t := by
  intro μ F
  let G := fun v (p : FlatRecord S I J T) => finiteGaussianFlatLogWeightV4 V a (L v) s T (B v) p
  let Q := fun p : FlatRecord S I J T => P (terminalSamplesV4 T p.2)
  let F₁ := fun v p => Real.exp (G v p) * deriv (fun w => G w p) v * Q p
  have hQ : Measurable Q := hP.comp ((measurable_terminalSamplesV4 (S:=S) T).comp measurable_snd)
  have hZ (σ : TerminalSpins S T) :
      ContDiffOn ℝ 2 (fun p : ℝ × FlatNoise I J T => G p.1 (p.2,σ)) (U ×ˢ univ) :=
    contDiffOn_finiteGaussianFlatLogWeightV4 V a U 2 L s T B
      (fun j hj => (hL j hj).of_le (by simp)) (hB.of_le (by simp))
      (fun j hj p hp => ((hF j hj).smooth p hp).of_le (by simp) |>.contDiffWithinAt) σ
  have hD (v : ℝ) (hv : v ∈ Ioo l u) (p : FlatRecord S I J T) :
      HasDerivAt (fun w => F w p) (F₁ v p) v := by
    have h := (hZ p.2).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hw => ⟨hw,mem_univ p.1⟩ : MapsTo (fun w : ℝ => (w,p.1)) U (U ×ˢ univ))
    exact (((h.contDiffAt (hU.mem_nhds (hc (Ioo_subset_Icc_self hv)))).differentiableAt
      (by norm_num)).hasDerivAt.exp).mul_const _
  have hMeas (i : ℕ) (hi : i ≤ 2) (v : ℝ) (hv : v ∈ Ioo l u) :
      Measurable (fun p : FlatRecord S I J T => iteratedDeriv i (fun w => G w p) v) := by
    apply measurable_from_prod_countable_left
    intro σ
    have hJoint : ContDiffOn ℝ 2 (fun p : FlatNoise I J T × ℝ => G p.2 (p.1,σ)) (univ ×ˢ U) :=
      (hZ σ).comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hp => ⟨hp.2,mem_univ _⟩)
    exact measurable_iteratedDeriv_slice (fun p : FlatNoise I J T × ℝ => G p.2 (p.1,σ))
      hU hJoint i hi v (hc (Ioo_subset_Icc_self hv))
  have hm₀ (v : ℝ) (hv : v ∈ Ioo l u) : Measurable (F v) :=
    ((show Measurable (G v) from hMeas 0 (by norm_num) v hv).exp).mul hQ
  have hm₁ : Measurable (F₁ t) :=
    (((show Measurable (G t) from hMeas 0 (by norm_num) t ht).exp).mul
      (by simpa only [iteratedDeriv_one] using hMeas 1 (by norm_num) t ht)).mul hQ
  choose K R hK hR hVal hJets using fun σ : TerminalSpins S T =>
    finiteGaussianFlatLogWeight_boundsV4 V a ha L hU l u hc s T hL hF B hB σ
  let M := ∑ σ, K σ
  let N := ∑ σ, R σ
  have hM : 0 ≤ M := Finset.sum_nonneg (fun σ _ => hK σ)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun σ _ => hR σ)
  have HK (σ : TerminalSpins S T) : K σ ≤ M := Finset.single_le_sum (fun τ _ => hK τ) (Finset.mem_univ σ)
  have HR (σ : TerminalSpins S T) : R σ ≤ N := Finset.single_le_sum (fun τ _ => hR τ) (Finset.mem_univ σ)
  let D := fun p : FlatRecord S I J T => C * Real.exp M * (1+M) * Real.exp ((M+N)*‖p.1‖)
  have : IsFiniteMeasure (terminalSpinCountingLaw S T) := isFiniteMeasure_terminalSpinCountingLaw S T
  have hInt : Integrable D μ :=
    ((integrable_exp_mul_norm_gaussian (stdGaussian (FlatNoise I J T)) (M+N)).comp_fst
      (terminalSpinCountingLaw S T)).const_mul _
  have hv (v : ℝ) (hv : v ∈ Ioo l u) (p : FlatRecord S I J T) :
      Real.exp (G v p) ≤ Real.exp M * Real.exp (M*‖p.1‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := (le_abs_self _).trans ((hVal p.2 v hv p.1).trans
      (mul_le_mul_of_nonneg_right (HK p.2) (by positivity)))
    linarith only [h]
  have hd (v : ℝ) (hv : v ∈ Ioo l u) (p : FlatRecord S I J T) :
      |deriv (fun w => G w p) v| ≤ M * Real.exp (N*‖p.1‖) := by
    have hj := hJets p.2 1 (by norm_num) v hv p.1
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,iteratedDeriv_one] at hj
    exact hj.trans (mul_le_mul (HK p.2) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (HR p.2) (norm_nonneg _))) (by positivity) hM)
  have hb₀ (p : FlatRecord S I J T) : ‖F t p‖ ≤ D p := by
    change |Real.exp (G t p) * Q p| ≤ _
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have hExp : Real.exp (M*‖p.1‖) ≤ Real.exp ((M+N)*‖p.1‖) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (norm_nonneg _))
    calc
      _ ≤ (Real.exp M * Real.exp ((M+N)*‖p.1‖)) * C :=
        mul_le_mul ((hv t ht p).trans (mul_le_mul_of_nonneg_left hExp (by positivity)))
          (hb _) (abs_nonneg _) (by positivity)
      _ = C * Real.exp M * Real.exp ((M+N)*‖p.1‖) := by ring
      _ ≤ D p := by
        simpa only [D,mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM : (1 : ℝ) ≤ 1+M)
            (mul_nonneg hC (Real.exp_pos _).le)) (Real.exp_pos _).le
  have hb₁ (p : FlatRecord S I J T) (v : ℝ) (hv' : v ∈ Ioo l u) : ‖F₁ v p‖ ≤ D p := by
    change |Real.exp (G v p) * deriv (fun w => G w p) v * Q p| ≤ _
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp M * Real.exp (M*‖p.1‖)) * (M * Real.exp (N*‖p.1‖)) * C :=
        mul_le_mul (mul_le_mul (hv v hv' p) (hd v hv' p) (abs_nonneg _) (by positivity))
          (hb _) (abs_nonneg _) (by positivity)
      _ = C * Real.exp M * M * Real.exp ((M+N)*‖p.1‖) := by rw [add_mul,Real.exp_add]; ring
      _ ≤ D p := by dsimp [D]; gcongr; linarith
  have hmNear : ∀ᶠ v in nhds t, AEStronglyMeasurable (F v) μ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv using (hm₀ v hv).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=F₁) (bound:=D)
    (isOpen_Ioo.mem_nhds ht) hmNear
    (hInt.mono' (hm₀ t ht).aestronglyMeasurable (.of_forall hb₀)) hm₁.aestronglyMeasurable
    (.of_forall hb₁) hInt (.of_forall fun p v hv => hD v hv p)
  have he : (fun p => deriv (fun v => F v p) t) = F₁ t := funext fun p => (hD t ht p).deriv
  rw [he]
  refine ⟨h.1,h.2.congr_of_eventuallyEq ?_⟩
  exact Filter.Eventually.of_forall fun v => (finiteGaussianSpinNumeratorV4_eq_flat
    V a ha (L v) s T (B v) P hP C hC hb)

private theorem flatWeight_diagonal_deriv (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {U : Set ℝ} (hU : IsOpen U) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ ∞ (fun t => L t j) U)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (B : ℝ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U)
    (p : FlatRecord S I J T) (c : ℝ) {t : ℝ} (ht : t ∈ U) :
    let F := fun x y => Real.exp (finiteGaussianFlatLogWeightV4 V a (L x) s T (B y) p) * c
    deriv (fun v => F v v) t = deriv (fun v => F v t) t + deriv (F t) t := by
  intro F
  let W := U ×ˢ U
  let H := fun q : ℝ × ℝ => B q.2 (finiteGaussianLeft p.1)
  have hθ : MapsTo (Prod.fst : ℝ × ℝ → ℝ) W U := fun _ h => h.1
  have hH : ContDiffOn ℝ 1 H W :=
    ((hB.of_le (by simp)).comp contDiffOn_snd (fun _ h => h.2)).clm_apply contDiffOn_const
  have hDepth : ContDiffOn ℝ 1 (fun q : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L q.1) d q.2) (U ×ˢ univ) :=
    fun q hq => ((hF d le_rfl).smooth q hq).of_le (by simp) |>.contDiffWithinAt
  have hRoot : ContDiffOn ℝ 1 (fun q : ℝ × ℝ =>
      finiteStateGaussianTerminalCascade V a (L q.1) d (H q)) W :=
    hDepth.comp (contDiffOn_fst.prodMk hH) (fun _ hq => ⟨hq.1,mem_univ _⟩)
  have hSub := contDiffOn_referenceLogDensityV4 V a U W 1 L T
    (fun j hj => (hL j hj).of_le (by simp))
    (fun j hj q hq => ((hF j hj).smooth q hq).of_le (by simp) |>.contDiffWithinAt)
    Prod.fst contDiffOn_fst hθ H hH (fun _ => finiteGaussianRight p.1) contDiffOn_const p.2
  let G := fun q : ℝ × ℝ => F q.1 q.2
  have hJoint : ContDiffOn ℝ 1 G W := by
    have h := (((contDiffOn_const (c := s)).mul hRoot).add hSub).exp.mul
      (contDiffOn_const (c := c))
    simpa only [G,F,finiteGaussianFlatLogWeightV4,
      finiteCascadeTreeReferenceRootFlatRecord,zero_add,H] using h
  let K := fderiv ℝ G (t,t)
  have htW : (t,t) ∈ W := ⟨ht,ht⟩
  have hn : W ∈ nhds (t,t) := (hU.prod hU).mem_nhds htW
  have h : HasFDerivAt G K (t,t) := ((hJoint.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have sDiag : HasDerivAt (fun v : ℝ => (v,v)) (1,1) t := (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  have sX : HasDerivAt (fun v : ℝ => (v,t)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t t)
  have sY : HasDerivAt (fun v : ℝ => (t,v)) (0,1) t := (hasDerivAt_const t t).prodMk (hasDerivAt_id t)
  have hDiag := (h.comp_hasDerivAt (f := fun v : ℝ => (v,v)) t sDiag).deriv
  have hX := (h.comp_hasDerivAt (f := fun v : ℝ => (v,t)) t sX).deriv
  have hY := (h.comp_hasDerivAt (f := fun v : ℝ => (t,v)) t sY).deriv
  change deriv (fun v => F v v) t = K (1,1) at hDiag
  change deriv (fun v => F v t) t = K (1,0) at hX
  change deriv (F t) t = K (0,1) at hY
  have hpair : ((1 : ℝ), (1 : ℝ)) = (1,0)+(0,1) := by ext <;> norm_num
  rw [hDiag,hX,hY,← map_add,← hpair]

theorem finiteGaussianSpinNumerator_diagonalDerivV5 (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ ∞ (fun t => L t j) U)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (B : ℝ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C) {t : ℝ} (ht : t ∈ Ioo l u) :
    let F := fun x y => finiteGaussianSpinNumeratorV4 V a (L x) s T (B y) P
    HasDerivAt (fun v => F v v) (deriv (fun v => F v t) t + deriv (F t) t) t := by
  intro F
  have htu := hc (Ioo_subset_Icc_self ht)
  have hFfixed (j : ℕ) (hj : j ≤ d) : ExponentialSmoothOn
      (fun p : ℝ × FiniteStateField S => finiteStateGaussianTerminalCascade V a (L t) j p.2) (U ×ˢ univ) := by
    let E := FiniteStateField S
    let A := (0 : ℝ × E →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)
    let b : ℝ × E := (t,0)
    let f := fun p : ℝ × E => finiteStateGaussianTerminalCascade V a (L p.1) j p.2
    have he (p : ℝ × E) : b+A p = (t,p.2) := by ext <;> simp [A,b]
    have hm (p : ℝ × E) : b+A p ∈ U ×ˢ (univ : Set E) := by rw [he]; exact ⟨htu,mem_univ _⟩
    have ho : (fun p : ℝ × E => f (b+A p)) = fun p => f (t,p.2) := funext fun p => congrArg f (he p)
    change ExponentialSmoothOn (fun p : ℝ × E => f (t,p.2)) (U ×ˢ univ)
    rw [← ho]
    refine ⟨fun p _ => ((hF j hj).smooth _ (hm p)).comp p
      (contDiffAt_const.add A.contDiff.contDiffAt), fun n => ?_⟩
    obtain ⟨K,R,hK,hR,hb⟩ := (hF j hj).bound n
    refine ⟨K * Real.exp (R*‖b‖) * ‖A‖^n,R*‖A‖,by positivity,by positivity,fun p _ => ?_⟩
    apply (norm_iteratedFDeriv_precomp_affine_le_at A b f p ((hF j hj).smooth _ (hm p)) n).trans
    have hNorm : ‖b+A p‖ ≤ ‖b‖+‖A‖*‖p‖ := (norm_add_le _ _).trans
      (add_le_add le_rfl (A.le_opNorm p))
    have hE : Real.exp (R*‖b+A p‖) ≤ Real.exp (R*‖b‖) * Real.exp (R*‖A‖*‖p‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hNorm hR]
    calc
      _ ≤ (K*Real.exp (R*‖b+A p‖))*‖A‖^n := mul_le_mul_of_nonneg_right (hb _ (hm p)) (by positivity)
      _ ≤ (K*(Real.exp (R*‖b‖)*Real.exp (R*‖A‖*‖p‖)))*‖A‖^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hK) (by positivity)
      _ = _ := by ring
  obtain ⟨_,hD⟩ := finiteGaussianLineDerivative V a ha L hU l u hc s T hL hF B hB P hP C hC hb ht
  obtain ⟨hIx,hX⟩ := finiteGaussianLineDerivative V a ha L hU l u hc s T hL hF
    (fun _ => B t) contDiffOn_const P hP C hC hb ht
  obtain ⟨hIy,hY⟩ := finiteGaussianLineDerivative V a ha (fun _ => L t) hU l u hc s T
    (fun _ _ => contDiffOn_const) hFfixed B hB P hP C hC hb ht
  rw [hX.deriv,hY.deriv,← integral_add hIx hIy]
  convert hD using 1
  apply integral_congr_ae
  exact .of_forall fun p => (flatWeight_diagonal_deriv V a L hU s T hL hF B hB p
    (P (terminalSamplesV4 T p.2)) htu).symm

end Product
end SKUpper.Marked
