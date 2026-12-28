module
public import SKUpper.Route.Marked.ClockWholeProductHeat
public import SKUpper.MarkedAdapters.ClockPotentialTraceCancellationV5
public import SKUpper.MarkedAdapters.ClockFiniteTraceContractionV5
public import FourPapersCommon.ExponentialDensityHessian
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
public import FourPapersCommon.GenericFiniteStateCascadeBounds
import all SKUpper.MarkedAdapters.ClockFiniteTraceContractionV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped ContDiff Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route.MarkedHeat

open private finite_trace_contract from SKUpper.MarkedAdapters.ClockFiniteTraceContractionV5

private theorem left_single_inl {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq (I ⊕ J)] (e : I) :
    finiteGaussianLeft (J:=J) (EuclideanSpace.single (Sum.inl e) 1) = EuclideanSpace.single e 1 := by
  ext i
  simp [finiteGaussianLeft,PiLp.single_apply]

private theorem right_single_inl {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq (I ⊕ J)] (e : I) :
    finiteGaussianRight (J:=J) (EuclideanSpace.single (Sum.inl e) 1) = 0 := by
  ext i
  simp [finiteGaussianRight]

private theorem left_single_inr {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq (I ⊕ J)] (e : J) :
    finiteGaussianLeft (I:=I) (EuclideanSpace.single (Sum.inr e) 1) = 0 := by
  ext i
  simp [finiteGaussianLeft]

private theorem right_single_inr {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq J] [DecidableEq (I ⊕ J)] (e : J) :
    finiteGaussianRight (I:=I) (EuclideanSpace.single (Sum.inr e) 1) = EuclideanSpace.single e 1 := by
  ext i
  simp [finiteGaussianRight,PiLp.single_apply]

private theorem selected_vertexCLM_eq_rankOne {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (Δ : ℕ → ℝ)
    (i : I) (K : FiniteStateField S) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (v : FiniteCascadeRecordVertex T) (e : GaussianCoordinateIndex (I ⊕ I) T)
    (he : liftEdgeMask (Sum.elim (fun _ => false) (fun _ => true)) T e = true) :
    let L := fun p => finiteStateGaussianSumMap (A p) ((Δ p) • (EuclideanSpace.proj i).smulRight K)
    let M := fun p => (Δ p) • (EuclideanSpace.proj (Sum.inr i : I ⊕ I)).smulRight K
    finiteCascadeRecordVertexCLM L T v (0,EuclideanSpace.single e 1) =
      finiteCascadeRecordVertexCLM M T v (0,EuclideanSpace.single e 1) := by
  classical
  intro L M
  induction v with
  | root T => rfl
  | @child d T v ih =>
    simp only [finiteCascadeRecordVertexCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      add_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',zero_add]
    cases e with
    | inl e =>
      cases e with
      | inl _ => contradiction
      | inr e =>
        simp only [left_single_inl,right_single_inl,
          finiteCascadeRecordVertexCLM_initial]
        simp only [L,M,finiteStateGaussianSumMap_apply,left_single_inr,
          right_single_inr,map_zero,zero_add,smul_apply,ContinuousLinearMap.smulRight_apply]
        congr 2
        simp [PiLp.proj_apply,PiLp.single_apply]
    | inr e =>
      simp only [left_single_inr,right_single_inr,map_zero]
      exact ih e he
  | left _ ih =>
    simp only [finiteCascadeRecordVertexCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    cases e with
    | inl e => simpa only [left_single_inl] using ih e he
    | inr _ => simp only [left_single_inr,finiteCascadeRecordVertexCLM_initial]
  | right _ ih =>
    simp only [finiteCascadeRecordVertexCLM,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    cases e with
    | inl _ => simp only [right_single_inl,finiteCascadeRecordVertexCLM_initial]
    | inr e => simpa only [right_single_inr] using ih e he

private theorem maskedPathCoefficient_zero {I : Type} [Fintype I] [DecidableEq I]
    (Δ : ℕ → ℝ) (i : I) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (v : FiniteCascadeRecordVertex T) (e : GaussianCoordinateIndex (I ⊕ I) T)
    (he : liftEdgeMask (Sum.elim (fun _ => false) (fun _ => true)) T e = false) :
    finiteCascadePathCoefficient Δ (Sum.inr i : I ⊕ I) v e = 0 := by
  induction v with
  | root => rfl
  | child _ ih =>
    cases e with
    | inl e => cases e with | inl e => simp [finiteCascadePathCoefficient] | inr e => contradiction
    | inr e => exact ih e he
  | left _ ih => cases e with | inl e => exact ih e he | inr e => rfl
  | right _ ih => cases e with | inl e => rfl | inr e => exact ih e he

private theorem linear_pullback_jets {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : F → ℝ) (hU : ContDiff ℝ 2 U) (L : E →L[ℝ] F) (z e : E) :
    fderiv ℝ (U ∘ L) z e = fderiv ℝ U (L z) (L e) ∧
    fderiv ℝ (fderiv ℝ (U ∘ L)) z e e = fderiv ℝ (fderiv ℝ U) (L z) (L e) (L e) := by
  have hD (z : E) : fderiv ℝ (U ∘ L) z e = fderiv ℝ U (L z) (L e) := by
    exact congrArg (fun A : E →L[ℝ] ℝ => A e)
      (((hU.differentiable (by norm_num) (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv)
  refine ⟨hD z,?_⟩
  have hf := hasFDerivAt_exponential_directional_field (U ∘ L) (hU.comp L.contDiff) z e
  have h := (hasFDerivAt_exponential_directional_field U hU (L z) (L e)).comp z L.hasFDerivAt
  rw [funext hD] at hf
  exact congrArg (fun A : E →L[ℝ] ℝ => A e) (hf.unique h)

theorem clockSelectedDensityTrace_eq_logTrace {ι : Type} [Fintype ι]
    (mask : ι → Bool) (L : ℝ × EuclideanSpace ℝ ι → ℝ) (t : ℝ) (z : EuclideanSpace ℝ ι)
    (hL : DifferentiableAt ℝ L (t,z)) (hS : ContDiff ℝ 2 (fun z => L (t,z))) :
    let E := EuclideanSpace ℝ ι
    let F := fun p => Real.exp (L p)
    let b := EuclideanSpace.basisFun ι ℝ
    fderiv ℝ F (t,z) (1,0) + (1/2 : ℝ) * ∑ e, (if mask e then
      fderiv ℝ (fderiv ℝ (fun y : E => F (t,y))) z (b e) (b e) else 0) =
    Real.exp (L (t,z)) * (fderiv ℝ L (t,z) (1,0) + (1/2 : ℝ) * ∑ e, (if mask e then
      (fderiv ℝ (fun y : E => L (t,y)) z (b e))^2 +
        fderiv ℝ (fderiv ℝ (fun y : E => L (t,y))) z (b e) (b e) else 0)) := by
  intro E F b
  have hT : fderiv ℝ F (t,z) (1,0) = Real.exp (L (t,z))*fderiv ℝ L (t,z) (1,0) := by
    unfold F
    rw [hL.hasFDerivAt.exp.fderiv]
    rfl
  have hF (e : ι) : (if mask e then fderiv ℝ (fderiv ℝ (fun y : E => F (t,y))) z (b e) (b e) else 0) =
      Real.exp (L (t,z)) * (if mask e then (fderiv ℝ (fun y : E => L (t,y)) z (b e))^2 +
        fderiv ℝ (fderiv ℝ (fun y : E => L (t,y))) z (b e) (b e) else 0) := by
    cases h : mask e with
    | false => simp
    | true =>
      have h₂ := exponentialDensityHessian_exp_potential (fun y => L (t,y)) hS z (b e) (b e)
      simp only [exponentialDensityHessian] at h₂
      simp only [F,ite_true,pow_two]
      rw [h₂]
      ring
  rw [hT]
  simp_rw [hF,← Finset.mul_sum]
  ring

theorem clockSelectedVertex_direction {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (Δ : ℕ → ℝ)
    (i : I) (K : FiniteStateField S) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (v : FiniteCascadeRecordVertex T) (e : GaussianCoordinateIndex (I ⊕ I) T)
    (he : liftEdgeMask (Sum.elim (fun _ => false) (fun _ => true)) T e = true) :
    let L := fun p => finiteStateGaussianSumMap (A p) ((Δ p) • (EuclideanSpace.proj i).smulRight K)
    frozenVertexCLM L B v (EuclideanSpace.single (Sum.inr e) 1) =
      finiteCascadePathCoefficient Δ (Sum.inr i : I ⊕ I) v e • K := by
  classical
  intro L
  unfold frozenVertexCLM
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    left_single_inr,right_single_inr,map_zero]
  rw [selected_vertexCLM_eq_rankOne A Δ i K T v e he]
  rw [finiteCascadeRecordVertexCLM_rank_one Δ (Sum.inr i) K T v 0,zero_add]
  apply congrArg (fun r : ℝ => r • K)
  rw [Finset.sum_eq_single e]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

private theorem fderiv_listSum {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (xs : List A) (f : A → E → F) (x : E) (hf : ∀ a ∈ xs, DifferentiableAt ℝ (f a) x) :
    fderiv ℝ (fun z => (xs.map (fun a => f a z)).sum) x = (xs.map (fun a => fderiv ℝ (f a) x)).sum := by
  suffices hf' : HasFDerivAt (fun z => (xs.map (fun a => f a z)).sum)
      (xs.map (fun a => fderiv ℝ (f a) x)).sum x from hf'.fderiv
  induction xs with
  | nil => exact hasFDerivAt_const 0 x
  | cons a xs ih =>
    exact ((hf a List.mem_cons_self).hasFDerivAt.add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))

private theorem listSum_eval {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (xs : List A) (f : A → E →L[ℝ] F) (e : E) :
    (xs.map f).sum e = (xs.map (fun a => f a e)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem clockWholeProductSpatialJets {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [Nonempty S] (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (σ : TerminalSpins S T)
    (t : ℝ) (z e : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T))
    (K : FiniteStateField S) (C : FiniteCascadeRecordVertex T → ℝ)
    (hC : ∀ v, frozenVertexCLM A B v e = C v • K) :
    let F := fun y => clockWholeProductLog V a s T L A B σ (t,y)
    let U := finiteStateGaussianTerminalCascade V a (L t)
    let H := fun v => frozenVertexCLM A B v z
    let leaves := observationLeaves T
    let charges := finiteCascadeVertexCharges a s T
    fderiv ℝ F z e = (leaves.map (fun i => C (observationLeafVertex T i) * K (observationLeafTerminalSpin T i σ))).sum -
      (charges.map (fun c => c.1*C c.2*fderiv ℝ (U c.2.depth) (H c.2) K)).sum ∧
    fderiv ℝ (fderiv ℝ F) z e e =
      -(charges.map (fun c => c.1*(C c.2)^2*fderiv ℝ (fderiv ℝ (U c.2.depth)) (H c.2) K K)).sum := by
  intro F U H leaves charges
  let Z := FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)
  let τ := fun i => observationLeafTerminalSpin T i σ
  let x := frozenVertexCLM (T:=T) A B
  let W := fun i => (EuclideanSpace.proj (τ i)).comp (x (observationLeafVertex T i))
  let f := fun i (y : Z) => W i y + V (τ i)
  let g := fun (c : ℝ × FiniteCascadeRecordVertex T) y => c.1 * (U c.2.depth ∘ x c.2) y
  have hU (j : ℕ) : ContDiff ℝ 2 (U j) :=
    contDiff_two_finiteStateGaussianTerminalCascade V a ha (L t) j
  have hf (i : ObservationLeaf T) : ContDiff ℝ 2 (f i) := (W i).contDiff.add contDiff_const
  have hg (c : ℝ × FiniteCascadeRecordVertex T) : ContDiff ℝ 2 (g c) :=
    contDiff_const.mul ((hU _).comp (x c.2).contDiff)
  have hsum {ι : Type} (xs : List ι) (f : ι → Z → ℝ) (h : ∀ i, ContDiff ℝ 2 (f i)) :
      ContDiff ℝ 2 (fun y => (xs.map (fun i => f i y)).sum) := by
    induction xs with
    | nil => exact contDiff_const
    | cons i xs ih => exact (h i).add ih
  have hF : ContDiff ℝ 2 F := (hsum leaves f hf).sub (hsum charges g hg)
  have hf' (i : ObservationLeaf T) (y : Z) : fderiv ℝ (f i) y e = C (observationLeafVertex T i) * K (τ i) := by
    change fderiv ℝ (fun y => W i y + V (τ i)) y e = _
    rw [fderiv_add_const,(W i).fderiv]
    change (x (observationLeafVertex T i) e) (τ i) = _
    rw [hC]
    rfl
  have hF' (y : Z) : fderiv ℝ F y e =
      (leaves.map (fun i => C (observationLeafVertex T i) * K (τ i))).sum -
        (charges.map (fun c => fderiv ℝ (g c) y e)).sum := by
    change fderiv ℝ (fun y => (leaves.map (fun i => f i y)).sum - (charges.map (fun c => g c y)).sum) y e = _
    rw [fderiv_fun_sub ((hsum leaves f hf).differentiable (by norm_num) y)
      ((hsum charges g hg).differentiable (by norm_num) y)]
    rw [fderiv_listSum leaves f y (fun i _ => (hf i).differentiable (by norm_num) y),
      fderiv_listSum charges g y (fun c _ => (hg c).differentiable (by norm_num) y)]
    simp only [sub_apply,listSum_eval,hf']
    rfl
  have hg' (c : ℝ × FiniteCascadeRecordVertex T) (y : Z) :
      fderiv ℝ (g c) y e = c.1*C c.2*fderiv ℝ (U c.2.depth) (x c.2 y) K := by
    unfold g
    rw [fderiv_const_mul (((hU _).comp (x c.2).contDiff).differentiable (by norm_num) y),smul_apply,smul_eq_mul,
      (linear_pullback_jets _ (hU c.2.depth) (x c.2) y e).1,hC,map_smul,smul_eq_mul]
    ring
  constructor
  · simp only [hF',hg',H,τ,x]
  have hD (c : ℝ × FiniteCascadeRecordVertex T) :
      HasFDerivAt (fun y => fderiv ℝ (g c) y e) ((exponentialDensityHessian (g c) z).flip e) z :=
    hasFDerivAt_exponential_directional_field _ (hg c) _ _
  have hJet := (hasFDerivAt_exponential_directional_field _ hF z e).fderiv
  rw [funext hF'] at hJet
  have hJ := congrArg (fun A : Z →L[ℝ] ℝ => A e) hJet
  rw [fderiv_const_sub, fderiv_listSum _ _ _ (fun c _ => (hD c).differentiableAt)] at hJ
  simp only [neg_apply,listSum_eval,exponentialDensityHessian] at hJ
  apply hJ.symm.trans
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  have hG (y : Z) : fderiv ℝ (g c) y e = c.1 * fderiv ℝ (U c.2.depth ∘ x c.2) y e := by
    rw [show g c = (fun y => c.1 * (U c.2.depth ∘ x c.2) y) from rfl,
      fderiv_const_mul (((hU _).comp (x c.2).contDiff).differentiable (by norm_num) y),smul_apply,smul_eq_mul]
  have dG := (hD c).fderiv
  rw [funext hG, fderiv_const_mul ((hasFDerivAt_exponential_directional_field _
    ((hU _).comp (x c.2).contDiff) z e).differentiableAt)] at dG
  have dd := congrArg (fun A : Z →L[ℝ] ℝ => A e) dG
  rw [(hasFDerivAt_exponential_directional_field _ ((hU _).comp (x c.2).contDiff) z e).fderiv] at dd
  simp only [smul_apply,smul_eq_mul,exponentialDensityHessian] at dd
  rw [(hD c).fderiv,ContinuousLinearMap.flip_apply,exponentialDensityHessian]
  change c.1 * fderiv ℝ (fderiv ℝ (U c.2.depth ∘ x c.2)) z e e =
    fderiv ℝ (fderiv ℝ (g c)) z e e at dd
  rw [← dd,(linear_pullback_jets _ (hU c.2.depth) (x c.2) z e).2,hC]
  simp only [map_smul,smul_apply,smul_eq_mul,H,x]
  ring

theorem clockWholeProductLog_timeJet {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (σ : TerminalSpins S T)
    (t : ℝ) (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T))
    (vJet : FiniteCascadeRecordVertex T → ℝ)
    (hv : ∀ v, HasDerivAt (fun x => finiteStateGaussianTerminalCascade V a (L x) v.depth
      (frozenVertexCLM A B v z)) (vJet v) t)
    (hLog : DifferentiableAt ℝ (clockWholeProductLog V a s T L A B σ) (t,z)) :
    fderiv ℝ (clockWholeProductLog V a s T L A B σ) (t,z) (1,0) =
      -( (finiteCascadeVertexCharges a s T).map (fun c => c.1*vJet c.2)).sum := by
  let ℓ := clockWholeProductLog V a s T L A B σ
  let g := fun (c : ℝ × FiniteCascadeRecordVertex T) x => c.1 *
    finiteStateGaussianTerminalCascade V a (L x) c.2.depth (frozenVertexCLM A B c.2 z)
  have hs (xs : List (ℝ × FiniteCascadeRecordVertex T)) :
      HasDerivAt (fun x => (xs.map fun c => g c x).sum) (xs.map fun c => c.1*vJet c.2).sum t := by
    induction xs with
    | nil => exact hasDerivAt_const t 0
    | cons c xs ih => exact ((hv c.2).const_mul c.1).add ih
  let C := ((observationLeaves T).map (fun i =>
    let τ := observationLeafTerminalSpin T i σ
    frozenVertexCLM A B (observationLeafVertex T i) z τ + V τ)).sum
  have hD : HasDerivAt (fun x => ℓ (x,z))
      (-( (finiteCascadeVertexCharges a s T).map (fun c => c.1*vJet c.2)).sum) t := by
    change HasDerivAt (fun x => C-((finiteCascadeVertexCharges a s T).map (fun c => g c x)).sum) _ t
    exact (hs (finiteCascadeVertexCharges a s T)).const_sub C
  have hIn : HasDerivAt (fun x => (x,z)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hLog' : DifferentiableAt ℝ ℓ (t,z) := hLog
  have hOut := hLog'.hasFDerivAt.comp_hasDerivAt t hIn
  simp only [Function.comp_def] at hOut
  exact hOut.unique hD

private theorem commonPathDepth_self {d : ℕ} (T : FiniteTerminalGenealogy d)
    (v : FiniteCascadeRecordVertex T) : finiteCascadeCommonPathDepth T v v = v.depth := by
  induction v with
  | root T => cases T <;> rfl
  | child _ ih => exact ih
  | left _ ih => exact ih
  | right _ ih => exact ih

private theorem list_map_sum_fin {A : Type} (xs : List A) (f : A → ℝ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := by
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]

theorem clockWholeProductSpatialTrace {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [Nonempty S] [DecidableEq I] [DecidableEq J]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput (I ⊕ I) →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (σ : TerminalSpins S T) (t : ℝ) (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex (I ⊕ I) T))
    (i : I) (K : FiniteStateField S) (Q Δ : ℕ → ℝ) (hΔ : ∀ p, (Δ p)^2 = Q p-Q (p+1)) :
    let c : I ⊕ I → Bool := Sum.elim (fun _ => false) (fun _ => true)
    let mask := clockReferenceMask (J:=J) T c
    let A' := fun p => finiteStateGaussianSumMap (A p) ((Δ p) • (EuclideanSpace.proj i).smulRight K)
    let F := fun y => clockWholeProductLog V a s T L A' B σ (t,y)
    let U := finiteStateGaussianTerminalCascade V a (L t)
    let leaves := observationLeaves T
    let charges := finiteCascadeVertexCharges a s T
    let X := Fin leaves.length ⊕ Fin charges.length
    let v : X → FiniteCascadeRecordVertex T := Sum.elim
      (fun p => observationLeafVertex T leaves[p.val]) (fun p => charges[p.val].2)
    let H := fun w => frozenVertexCLM A' B w z
    let f : X → ℝ := Sum.elim (fun p => K (observationLeafTerminalSpin T leaves[p.val] σ))
      (fun p => -charges[p.val].1 * fderiv ℝ (U charges[p.val].2.depth) (H charges[p.val].2) K)
    let J₀ := fun w => fderiv ℝ (fderiv ℝ (U w.depth)) (H w) K K
    (∑ e : J ⊕ GaussianCoordinateIndex (I ⊕ I) T, if mask e then
      (fderiv ℝ F z (EuclideanSpace.basisFun _ ℝ e))^2 +
        fderiv ℝ (fderiv ℝ F) z (EuclideanSpace.basisFun _ ℝ e) (EuclideanSpace.basisFun _ ℝ e)
      else 0) =
    (∑ p : Fin leaves.length ⊕ Fin charges.length, ∑ l : Fin leaves.length ⊕ Fin charges.length, f p * f l * (Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d)) -
      (charges.map (fun z => z.1 * J₀ z.2 * (Q z.2.depth-Q d))).sum := by
  classical
  intro c mask A' F U leaves charges X v H f J₀
  let _ : Fintype X := inferInstanceAs (Fintype (Fin leaves.length ⊕ Fin charges.length))
  let C := fun (e : GaussianCoordinateIndex (I ⊕ I) T) w => finiteCascadePathCoefficient Δ (Sum.inr i) w e
  let h : X → ℝ := Sum.elim (fun _ => 0) (fun p => charges[p.val].1 * J₀ charges[p.val].2)
  have hP (p l : X) : (∑ e, C e (v p)*C e (v l)) = Q (finiteCascadeCommonPathDepth T (v p) (v l))-Q d := by
    rw [show (∑ e, C e (v p)*C e (v l)) = _ from finiteCascadePathCoefficient_covariance Δ (Sum.inr i) T (v p) (v l)]
    exact finiteCascadeCommonPathQuadratic_eq_clock Δ Q hΔ T (v p) (v l)
  have hMain := finite_trace_contract f h (fun p e => C e (v p))
  simp_rw [hP] at hMain
  have hDiag : (∑ p : X, h p * (Q (finiteCascadeCommonPathDepth T (v p) (v p))-Q d)) =
      (charges.map (fun w => w.1 * J₀ w.2 * (Q w.2.depth-Q d))).sum := by
    rw [Fintype.sum_sum_type,list_map_sum_fin]
    simp [v,h,commonPathDepth_self]
  rw [hDiag] at hMain
  rw [← hMain,Fintype.sum_sum_type]
  simp only [mask,clockReferenceMask,Sum.elim_inl,Bool.false_eq_true,ite_false,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro e _
  change (if liftEdgeMask c T e then
      (fderiv ℝ F z (EuclideanSpace.basisFun (J ⊕ GaussianCoordinateIndex (I ⊕ I) T) ℝ (Sum.inr e)))^2 +
        fderiv ℝ (fderiv ℝ F) z (EuclideanSpace.basisFun (J ⊕ GaussianCoordinateIndex (I ⊕ I) T) ℝ (Sum.inr e)) (EuclideanSpace.basisFun (J ⊕ GaussianCoordinateIndex (I ⊕ I) T) ℝ (Sum.inr e))
      else 0) = _
  cases he : liftEdgeMask c T e with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have hz (w : FiniteCascadeRecordVertex T) : C e w = 0 := maskedPathCoefficient_zero Δ i T w e he
    simp [hz]
  | true =>
    simp only [ite_true,EuclideanSpace.basisFun_apply]
    have hC (w : FiniteCascadeRecordVertex T) :
        frozenVertexCLM A' B w (EuclideanSpace.single (Sum.inr e) 1) = C e w • K :=
      clockSelectedVertex_direction A B Δ i K T w e he
    obtain ⟨h₁,h₂⟩ := clockWholeProductSpatialJets V a ha s T L A' B σ t z _ K (C e) hC
    rw [h₁,h₂]
    change ((_ - _)^2 + -_) = _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [f,v,h,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,
      list_map_sum_fin]
    congr 2
    · rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
      dsimp only [U,H,leaves,charges]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring
    · apply Finset.sum_congr rfl
      intro p _
      ring

end SKUpper.Route.MarkedHeat
