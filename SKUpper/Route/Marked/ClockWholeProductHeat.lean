module
public import SKUpper.MarkedAdapters.ClockFiniteSplitNumeratorV5
public import SKUpper.MarkedAdapters.ClockFiniteVertexLogV5
public import SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
public import SKUpper.MarkedAdapters.FiniteGaussianLogWeightJetsV4
public import SKUpper.MarkedAdapters.FiniteProfileTreeMeshV3
public import FourPapersCommon.FiniteCascadeTreeVertexLinear
public import FourPapersCommon.FiniteObservationTrimLeafGeometry
public import FourPapersCommon.FiniteCascadeReferenceTerminalProjection
public import FourPapersCommon.FiniteCascadeTreeReferenceSpins
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
public import FourPapersCommon.ExponentialParameterHeatBounds
public import FourPapersCommon.ExponentialBoundedLinear
public import FourPapersCommon.ExponentialSmoothAlgebra
public import FourPapersCommon.GaussianSelectedParameterHeat
import all SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy
open QuantitativePaper SpinGlass.AT SKUpper.Marked SKUpper.Marked.ClockRetained
open scoped ContDiff Topology

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private logPartition_param_expSmooth from SKUpper.MarkedAdapters.FiniteSignedCascadeRegularityV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private theorem expSmooth_movingCascade {S : Type} [Fintype S] [Nonempty S] {m : ℕ}
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (A B : ℕ → Field m →L[ℝ] FiniteStateField S) (d : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let L := fun x i => finiteStateGaussianSumMap (A i) (Real.sqrt x • B i)
    ∃ l u, 0 < l ∧ t ∈ Ioo l u ∧ u < 1 ∧ ∀ j ≤ d,
      ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
        finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (Ioo l u ×ˢ univ) := by
  intro L
  induction d with
  | zero =>
    refine ⟨t/2,(t+1)/2,by linarith [ht.1],⟨by linarith [ht.1],by linarith [ht.2]⟩,
      by linarith [ht.2],?_⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact logPartition_param_expSmooth V _
  | succ d ih =>
    obtain ⟨l,u,hl,hm,hu,hF⟩ := ih
    let l₁ := (l+t)/2
    let u₁ := (u+t)/2
    let l₂ := (l₁+t)/2
    let u₂ := (u₁+t)/2
    have hll : l < l₁ := by dsimp [l₁]; linarith [hm.1]
    have huu : u₁ < u := by dsimp [u₁]; linarith [hm.2]
    have h₁ : t ∈ Ioo l₁ u₁ := ⟨by dsimp [l₁]; linarith [hm.1],by dsimp [u₁]; linarith [hm.2]⟩
    have hll' : l₁ < l₂ := by dsimp [l₂]; linarith [h₁.1]
    have huu' : u₂ < u₁ := by dsimp [u₂]; linarith [h₁.2]
    have h₂ : t ∈ Ioo l₂ u₂ := ⟨by dsimp [l₂]; linarith [h₁.1],by dsimp [u₂]; linarith [h₁.2]⟩
    let F := fun x => finiteStateGaussianTerminalCascade V a (L x) d
    let F₁ := fun (x : ℝ) => finiteStateGaussianStep (a d) (Real.sqrt x • B d) (F x)
    have hLip (x : ℝ) : LipschitzWith 1 (F x) :=
      finiteStateGaussianTerminalCascade_lipschitz V a (fun i => (ha i).le) (L x) d
    have hF₁ : ExponentialSmoothOn (Function.uncurry F₁) (Ioo l₁ u₁ ×ˢ univ) :=
      finiteGaussianScalarAmplitudeCell_smoothV4 F _ isOpen_Ioo (hF d le_rfl) hLip _ (ha d) (B d)
        Real.sqrt (fun x hx => ((contDiffAt_id (x:=x)).sqrt (hl.trans hx.1).ne').contDiffWithinAt)
        l₁ u₁ (fun x hx => ⟨hll.trans_le hx.1,hx.2.trans_lt huu⟩)
    have hLip₁ (x : ℝ) : LipschitzWith 1 (F₁ x) :=
      finiteStateGaussianStep_lipschitz (F x) (hLip x) _ (ha d).le _
    have hF₂ := finiteGaussianScalarAmplitudeCell_smoothV4 F₁ _ isOpen_Ioo hF₁ hLip₁ _ (ha d) (A d)
      (fun _ => 1) contDiffOn_const l₂ u₂ (fun x hx => ⟨hll'.trans_le hx.1,hx.2.trans_lt huu'⟩)
    refine ⟨l₂,u₂,hl.trans (hll.trans hll'),h₂,huu'.trans (huu.trans hu),?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · apply hF₂.congr
      intro x _
      exact Eventually.of_forall fun y => by
        simp only [one_smul,F₁,F]
        exact finiteStateGaussianStep_convolution _ _ _ _ (hLip y.1) y.2
    · have h := hF j (Nat.le_of_lt_succ hj)
      have map {x : ℝ × FiniteStateField S} (hx : x ∈ Ioo l₂ u₂ ×ˢ univ) : x ∈ Ioo l u ×ˢ univ :=
        ⟨⟨hll.trans (hll'.trans hx.1.1),hx.1.2.trans (huu'.trans huu)⟩,mem_univ _⟩
      refine ⟨fun x hx => h.smooth x (map hx),fun n => ?_⟩
      obtain ⟨C,R,hC,hR,hB⟩ := h.bound n
      exact ⟨C,R,hC,hR,fun x hx => hB x (map hx)⟩

private theorem ExponentialSmooth_exp_of_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hF : ExponentialSmoothOn f U)
    (A B : ℝ) (hB : 0 ≤ B) (hL : ∀ x ∈ U, f x ≤ A+B*‖x‖) :
    ExponentialSmoothOn (fun x => Real.exp (f x)) U := by
  refine ⟨fun x hx => (hF.smooth x hx).exp, fun n => ?_⟩
  obtain ⟨C,R,hC,hR,h⟩ := hF.common_bound n
  refine ⟨(n.factorial:ℝ)*Real.exp A*C^n,B+n*R,by positivity,by positivity,fun x hx => ?_⟩
  have hF' : ContDiffOn ℝ n f U := fun y hy => ((hF.smooth y hy).of_le (by simp)).contDiffWithinAt
  have hBase : 1 ≤ C*Real.exp (R*‖x‖) := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_exp_iff.mpr (mul_nonneg hR (norm_nonneg _)))
  have hExp := norm_iteratedFDeriv_exp_le_on_open f U hU hF' le_rfl (C*Real.exp (R*‖x‖)) x hx
    (fun i hi hin => (h i hin x hx).trans (le_self_pow₀ hBase (by omega)))
  refine hExp.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hL x hx)) (by positivity)) (by positivity)).trans_eq ?_)
  rw [Real.exp_add,mul_pow,← Real.exp_nat_mul]
  rw [add_mul,Real.exp_add]
  ring

private theorem finiteSum_expSmooth {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (L : List A) (f : A → E → ℝ) (hf : ∀ a ∈ L, ExponentialSmoothOn (f a) s) :
    ExponentialSmoothOn (fun x => (L.map (fun a => f a x)).sum) s := by
  induction L with
  | nil => exact ExponentialSmoothOn.const 0 s
  | cons a L ih =>
    exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem finiteSum_linearGrowth {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (L : List A) (f : A → E → ℝ)
    (hf : ∀ a ∈ L, ∃ C ≥ 0, ∀ x ∈ s, |f a x| ≤ C*(1+‖x‖)) :
    ∃ C ≥ 0, ∀ x ∈ s, |(L.map (fun a => f a x)).sum| ≤ C*(1+‖x‖) := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨C,hC,hC'⟩ := hf a List.mem_cons_self
    obtain ⟨B,hB,hB'⟩ := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    refine ⟨C+B,add_nonneg hC hB,fun x hx => ?_⟩
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC' x hx) (hB' x hx))

private theorem chargeDepth_le {d : ℕ} (T : FiniteTerminalGenealogy d)
    (v : FiniteCascadeRecordVertex T) : v.depth ≤ d := by
  induction v with
  | root => exact le_rfl
  | child _ ih => exact ih.trans (Nat.le_succ _)
  | left _ ih => exact ih
  | right _ ih => exact ih

def frozenVertexCLM {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    {d : ℕ} {T : FiniteTerminalGenealogy d}
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (v : FiniteCascadeRecordVertex T) :
    FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T) →L[ℝ] FiniteStateField S :=
  (finiteCascadeRecordVertexCLM L T v).comp ((B.comp finiteGaussianLeft).prod finiteGaussianRight)

def clockWholeProductLog {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (σ : TerminalSpins S T)
    (p : ℝ × FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)) : ℝ :=
  ((observationLeaves T).map (fun i =>
    let τ := observationLeafTerminalSpin T i σ
    frozenVertexCLM A B (observationLeafVertex T i) p.2 τ + V τ)).sum -
  ((finiteCascadeVertexCharges a s T).map (fun c => c.1 *
    finiteStateGaussianTerminalCascade V a (L p.1) c.2.depth (frozenVertexCLM A B c.2 p.2))).sum

private theorem clockWholeProductDensity_expSmooth {S I J : Type} [Fintype S] [Fintype I]
    [Fintype J] [Nonempty S] (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (σ : TerminalSpins S T)
    (l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (Ioo l u ×ˢ univ)) :
    ExponentialSmoothOn (fun p => Real.exp (clockWholeProductLog V a s T L A B σ p)) (Ioo l u ×ˢ univ) := by
  let Z := FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)
  let W : Set (ℝ × Z) := Ioo l u ×ˢ univ
  let h := frozenVertexCLM (T:=T) A B
  let τ := fun i => observationLeafTerminalSpin T i σ
  let terminal (i : ObservationLeaf T) : (ℝ × Z) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (τ i)).comp ((h (observationLeafVertex T i)).comp (ContinuousLinearMap.snd ℝ ℝ Z))
  let f := fun i (p : ℝ × Z) => terminal i p + V (τ i)
  let g := fun (c : ℝ × FiniteCascadeRecordVertex T) (p : ℝ × Z) =>
    c.1 * finiteStateGaussianTerminalCascade V a (L p.1) c.2.depth (h c.2 p.2)
  have hf (i : ObservationLeaf T) : ExponentialSmoothOn (f i) W := by
    let L := terminal i
    have h : ExponentialSmoothOn (L : (ℝ × Z) → ℝ) W := by
      refine ⟨fun _ _ => L.contDiff.contDiffAt,fun n => ?_⟩
      refine ⟨‖L‖,1,norm_nonneg _,zero_le_one,fun p _ => ?_⟩
      rw [one_mul]
      cases n with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ‖p‖)) (norm_nonneg _))
      | succ n =>
        rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (L : (ℝ × Z) → ℝ) = fun _ => L from funext fun p => L.fderiv]
        cases n with
        | zero => simpa only [norm_iteratedFDeriv_zero,mul_one] using
            mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (norm_nonneg p)) (norm_nonneg L)
        | succ n => simp [iteratedFDeriv_succ_const,mul_nonneg (norm_nonneg L) (Real.exp_nonneg _)]
    exact h.add (ExponentialSmoothOn.const (V (τ i)) W)
  have hg (c : ℝ × FiniteCascadeRecordVertex T) : ExponentialSmoothOn (g c) W := by
    let P := (ContinuousLinearMap.fst ℝ ℝ Z).prod ((h c.2).comp (ContinuousLinearMap.snd ℝ ℝ Z))
    have hP := (hF c.2.depth (chargeDepth_le T c.2)).precompCLM P
      (fun p (hp : p ∈ W) => ⟨hp.1,mem_univ _⟩)
    exact (ExponentialSmoothOn.const c.1 W).bilinear hP (ContinuousLinearMap.mul ℝ ℝ)
  have hfL (i : ObservationLeaf T) : ∃ C ≥ 0, ∀ p ∈ W, |f i p| ≤ C*(1+‖p‖) := by
    refine ⟨‖terminal i‖+|V (τ i)|,by positivity,fun p _ => ?_⟩
    exact (abs_add_le _ _).trans (by
      have h₁ := (terminal i).le_opNorm p
      rw [Real.norm_eq_abs] at h₁
      nlinarith [mul_nonneg (abs_nonneg (V (τ i))) (norm_nonneg p),norm_nonneg (terminal i)])
  have hgL (c : ℝ × FiniteCascadeRecordVertex T) : ∃ C ≥ 0, ∀ p ∈ W, |g c p| ≤ C*(1+‖p‖) := by
    let F := fun (p : ℝ × FiniteStateField S) => finiteStateGaussianTerminalCascade V a (L p.1) c.2.depth p.2
    obtain ⟨C,R,hC,hR,hB⟩ := (hF c.2.depth (chargeDepth_le T c.2)).bound 0
    refine ⟨|c.1| * (C*Real.exp R+‖h c.2‖),by positivity,fun p hp => ?_⟩
    have ht : ‖(p.1,(0 : FiniteStateField S))‖ ≤ 1 := by
      rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),Real.norm_of_nonneg (hl.trans hp.1.1.le)]
      exact hp.1.2.le.trans hu
    have h0 : |F (p.1,0)| ≤ C*Real.exp R := by
      have hb := hB (p.1,0) ⟨hp.1,mem_univ _⟩
      simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht hR)) hC)
    have hLip := (finiteStateGaussianTerminalCascade_lipschitz V a ha (L p.1) c.2.depth).norm_sub_le (h c.2 p.2) 0
    simp only [Real.norm_eq_abs,sub_zero,NNReal.coe_one,one_mul] at hLip
    have h1 := ((h c.2).le_opNorm p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
    have h2 := abs_add_le (F (p.1,h c.2 p.2)-F (p.1,0)) (F (p.1,0))
    rw [sub_add_cancel] at h2
    have h₀ : |F (p.1,h c.2 p.2)| ≤ (C*Real.exp R+‖h c.2‖)*(1+‖p‖) := by
      calc
        _ ≤ ‖h c.2‖*‖p‖ + C*Real.exp R := h2.trans (add_le_add (hLip.trans h1) h0)
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC (Real.exp_pos R).le) (norm_nonneg p),norm_nonneg (h c.2)]
    rw [show g c p = c.1*F (p.1,h c.2 p.2) from rfl,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)
  obtain ⟨C,hC,h₁⟩ := finiteSum_linearGrowth W (observationLeaves T) f (fun i _ => hfL i)
  obtain ⟨B₀,hB₀,h₂⟩ := finiteSum_linearGrowth W (finiteCascadeVertexCharges a s T) g (fun c _ => hgL c)
  apply ExponentialSmooth_exp_of_linear _ W (isOpen_Ioo.prod isOpen_univ)
    ((finiteSum_expSmooth W _ f (fun i _ => hf i)).sub (finiteSum_expSmooth W _ g (fun c _ => hg c)))
    (C+B₀) (C+B₀) (add_nonneg hC hB₀)
  intro p hp
  have hb := (abs_sub _ _).trans (add_le_add (h₁ p hp) (h₂ p hp))
  exact (le_abs_self _).trans (hb.trans_eq (by ring))

def liftEdgeMask {I : Type} (c : I → Bool) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → GaussianCoordinateIndex I T → Bool
  | _, .leaf => Empty.elim
  | _, .advance T => Sum.elim c (liftEdgeMask c T)
  | _, .fork T U => Sum.elim (liftEdgeMask c T) (liftEdgeMask c U)

private theorem finiteCascadeEdgeMultiplier_mask {I : Type} (c : I → Bool) (v : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (e : GaussianCoordinateIndex I T) :
    finiteCascadeEdgeMultiplier (fun i => if c i then v else 1) T e =
      if liftEdgeMask c T e then v else 1 := by
  induction T with
  | leaf => exact e.elim
  | advance T ih => cases e with | inl e => rfl | inr e => exact ih e
  | fork T U ihT ihU => cases e with | inl e => exact ihT e | inr e => exact ihU e

private theorem gaussianSelectedScale_eq_diagonal {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {d : ℕ} (T : FiniteTerminalGenealogy d)
    (c : I → Bool) (t : ℝ) :
    gaussianSelectedScale (Sum.elim (fun _ : J => false) (liftEdgeMask c T)) t =
      finiteGaussianDiagonal (Sum.elim (fun _ : J => 1)
        (finiteCascadeEdgeMultiplier (fun i => if c i then Real.sqrt t else 1) T)) := by
  classical
  apply ContinuousLinearMap.ext
  intro z
  ext e
  rw [gaussianSelectedScale_apply,finiteGaussianDiagonal_apply]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    EuclideanSpace.basisFun_apply,PiLp.single_apply]
  rw [Finset.sum_eq_single e]
  · cases e with
    | inl _ => simp
    | inr e => simp [finiteCascadeEdgeMultiplier_mask]
  · intro e' _ h; simp [Ne.symm h]
  · simp

private theorem clockWholeProductLog_eq_flat {S I J : Type} [Fintype S] [Fintype I]
    [Fintype J] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (σ : TerminalSpins S T) (t : ℝ) (z : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)) :
    clockWholeProductLog V a s T L (L t) B σ (t,z) =
      finiteGaussianFlatLogWeightV4 V a (L t) s T B (z,σ) := by
  unfold finiteGaussianFlatLogWeightV4 finiteCascadeTreeReferenceRootFlatRecord
  dsimp only
  simp only [zero_add]
  rw [finiteClockLogWeight_eq_vertexSumsV5]
  unfold clockWholeProductLog frozenVertexCLM
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  simp_rw [finiteCascadeReference_vertex_field_eq_clm,
    ← observationLeafTerminalSpin_record,finiteCascadeRecordTerminalSpins_referenceFlat]

def clockReferenceMask {I J : Type} {d : ℕ} (T : FiniteTerminalGenealogy d) (c : I → Bool) :
    J ⊕ GaussianCoordinateIndex I T → Bool := Sum.elim (fun _ => false) (liftEdgeMask c T)

def clockWholeProductTrace {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [MeasurableSpace S] {d : ℕ} (T : FiniteTerminalGenealogy d)
    (V : S → ℝ) (a : ℕ → ℝ) (s : ℝ)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (c : I → Bool) (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ) (t : ℝ) : ℝ := by
  classical
  let Z := FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)
  let mask := clockReferenceMask (J:=J) T c
  let F σ := fun p : ℝ × Z => Real.exp (clockWholeProductLog V a s T L A B σ p)
  exact ∑ σ : TerminalSpins S T, P (terminalSamplesV4 T σ) *
    ∫ z : Z, let y := gaussianSelectedScale mask t z
      fderiv ℝ (F σ) (t,y) (1,0) + (1/2 : ℝ) * ∑ e, if mask e then
        fderiv ℝ (fderiv ℝ (fun x => F σ (t,x))) y (EuclideanSpace.basisFun _ ℝ e)
          (EuclideanSpace.basisFun _ ℝ e) else 0 ∂stdGaussian Z

theorem clockWholeProductHeat_finiteTree {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (s : ℝ)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (c : I → Bool) (P : FiniteCascadeGenealogy.Samples S T.asGenealogy → ℝ)
    (hP : Measurable P) (C : ℝ) (hC : 0 ≤ C) (hPb : ∀ σ, |P σ| ≤ C)
    (l u t : ℝ) (hl : 0 < l) (hu : u ≤ 1) (ht : t ∈ Ioo l u)
    (hL : ∀ x ∈ Ioo l u, ∀ i, L x i = (A i).comp
      (finiteGaussianDiagonal (fun j => if c j then Real.sqrt x else 1)))
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (Ioo l u ×ˢ univ)) :
    HasDerivAt (fun x => finiteGaussianSpinNumeratorV4 V a (L x) s T B P)
      (clockWholeProductTrace T V a s L A B c P t) t := by
  classical
  let Z := FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)
  let m := clockReferenceMask (J:=J) T c
  let μ := stdGaussian Z
  let F σ := fun p : ℝ × Z => Real.exp (clockWholeProductLog V a s T L A B σ p)
  let G (x : ℝ) (z : Z) (σ : (TerminalSpins S T)) := F σ (x,gaussianSelectedScale m x z)
  let p : (TerminalSpins S T) → ℝ := fun σ => P (terminalSamplesV4 T σ)
  have hS (σ : (TerminalSpins S T)) : ExponentialSmoothOn (F σ) (Ioo l u ×ˢ univ) :=
    clockWholeProductDensity_expSmooth V a ha s T L A B σ l u hl.le hu hF
  choose C₁ R hC₁ hR h₀ h₁ h₂ using fun σ : (TerminalSpins S T) => (hS σ).parameter_heat_bounds (F σ) l u
  have hderiv (σ : (TerminalSpins S T)) := hasDerivAt_gaussianSelected_parameter_heat_integral m (F σ) l u t
    (C₁ σ) (R σ) hl ht (hC₁ σ) (hR σ) (contDiffOn_of_exponentialSmoothOn (hS σ))
    (h₀ σ) (h₁ σ) (h₂ σ t ht)
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (TerminalSpins S T))) (fun σ _ => (hderiv σ).const_mul (p σ))
  change HasDerivAt (fun x => ∑ σ : (TerminalSpins S T), p σ * ∫ z, G x z σ ∂μ)
    (clockWholeProductTrace T V a s L A B c P t) t at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  have hEq (z : Z) (σ : (TerminalSpins S T)) :
      Real.exp (finiteGaussianFlatLogWeightV4 V a (L x) s T B (z,σ)) = G x z σ := by
    unfold G F
    rw [← clockWholeProductLog_eq_flat]
    congr 1
    have hL' : L x = fun i => (A i).comp (finiteGaussianDiagonal (fun j => if c j then Real.sqrt x else 1)) :=
      funext (hL x hx)
    have hR := finiteCascadeTreeReferenceRootFlatRecord_coordinate_scaling A
      (fun j => if c j then Real.sqrt x else 1) T B (0 : FiniteStateField S) z σ
    rw [← gaussianSelectedScale_eq_diagonal] at hR
    have hz : finiteCascadeTreeReferenceRootFlatRecord (L x) T B 0 (z,σ) =
        finiteCascadeTreeReferenceRootFlatRecord A T B 0 (gaussianSelectedScale m x z,σ) := by
      rw [hL']
      exact hR
    unfold clockWholeProductLog frozenVertexCLM
    have hVertex (v : FiniteCascadeRecordVertex T) :
        (finiteCascadeRecordVertexCLM (L x) T v) (B (finiteGaussianLeft z),finiteGaussianRight z) =
        (finiteCascadeRecordVertexCLM A T v) (B (finiteGaussianLeft (gaussianSelectedScale m x z)),
          finiteGaussianRight (gaussianSelectedScale m x z)) := by
      have hh := congrArg (fun q : FiniteStateField S × Records (FiniteStateField S) S T => v.field q.1 q.2) hz
      simpa only [finiteCascadeTreeReferenceRootFlatRecord,zero_add,finiteCascadeReference_vertex_field_eq_clm] using hh
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
    simp_rw [hVertex]
  have hG (σ : (TerminalSpins S T)) : Measurable (fun z => G x z σ) := by
    have hx' : ∀ z : Z, (x,gaussianSelectedScale m x z) ∈ Ioo l u ×ˢ (univ : Set Z) :=
      fun _ => ⟨hx,mem_univ _⟩
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro z
    change ContinuousAt ((F σ) ∘ (fun y : Z => (x,gaussianSelectedScale m x y))) z
    exact ContinuousAt.comp (f:=fun y : Z => (x,gaussianSelectedScale m x y)) (g:=F σ)
      ((hS σ).smooth _ (hx' z)).continuousAt
      ((continuous_const.prodMk (gaussianSelectedScale m x).continuous).continuousAt)
  have hpG : Measurable (fun z : Z × (TerminalSpins S T) => G x z.1 z.2 * p z.2) := by
    apply measurable_from_prod_countable_left
    intro σ
    change Measurable (fun y => G x y σ * p σ)
    exact (hG σ).mul_const (p σ)
  let C₂ := ∑ σ : (TerminalSpins S T), C₁ σ
  let R₂ := ∑ σ : (TerminalSpins S T), R σ
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg (fun σ _ => hC₁ σ)
  have hR₂ : 0 ≤ R₂ := Finset.sum_nonneg (fun σ _ => hR σ)
  let K := (Fintype.card (J ⊕ GaussianCoordinateIndex I T) : ℝ)*(1+Real.sqrt u)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let _ : IsFiniteMeasure (terminalSpinCountingLaw S T) := isFiniteMeasure_terminalSpinCountingLaw S T
  have hI : Integrable (fun z : Z × (TerminalSpins S T) => G x z.1 z.2 * p z.2) (μ.prod (terminalSpinCountingLaw S T)) := by
    apply Integrable.mono' ((((integrable_exp_mul_norm_gaussian μ (R₂*K)).const_mul (C₂*C)).comp_fst
      (terminalSpinCountingLaw S T))) hpG.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    have hCG : C₁ z.2 ≤ C₂ := Finset.single_le_sum (fun σ _ => hC₁ σ) (Finset.mem_univ z.2)
    have hRG : R z.2 ≤ R₂ := Finset.single_le_sum (fun σ _ => hR σ) (Finset.mem_univ z.2)
    have hN : ‖gaussianSelectedScale m x z.1‖ ≤ K*‖z.1‖ := norm_gaussianSelectedScale_le m x u hx.2.le _
    change ‖G x z.1 z.2 * p z.2‖ ≤ (C₂*C)*Real.exp ((R₂*K)*‖z.1‖)
    rw [norm_mul,Real.norm_eq_abs (p z.2)]
    calc
      _ ≤ (C₁ z.2 * Real.exp (R z.2 * ‖gaussianSelectedScale m x z.1‖))*C :=
        mul_le_mul (h₀ z.2 x hx _) (hPb _) (abs_nonneg _) (mul_nonneg (hC₁ z.2) (Real.exp_nonneg _))
      _ ≤ (C₂*C)*Real.exp ((R₂*K)*‖z.1‖) := by
        calc
          _ ≤ (C₂ * Real.exp (R₂ * (K*‖z.1‖)))*C := by
            gcongr
          _ = _ := by rw [mul_assoc R₂]; ring
  rw [finiteGaussianSpinNumeratorV4_eq_flat V a ha (L x) s T B P hP C hC hPb]
  change (∫ y : Z × (TerminalSpins S T), Real.exp (finiteGaussianFlatLogWeightV4 V a (L x) s T B y)*p y.2
    ∂μ.prod (terminalSpinCountingLaw S T)) = _
  have hEq' : (fun y : Z × TerminalSpins S T =>
      Real.exp (finiteGaussianFlatLogWeightV4 V a (L x) s T B y)*p y.2) =
      fun y => G x y.1 y.2*p y.2 := by
    funext y
    rcases y with ⟨z,σ⟩
    exact congrArg (fun q => q*p σ) (hEq z σ)
  rw [hEq',integral_prod_symm _ hI,terminalSpinCountingLaw_eq_count,integral_count]
  apply Finset.sum_congr rfl
  intro σ _
  change (∫ z : Z, G x z σ * p σ ∂μ) = p σ * ∫ z : Z, G x z σ ∂μ
  exact (integral_mul_const (μ := μ) (p σ) (fun z : Z => G x z σ)).trans
    (mul_comm _ (p σ))

theorem roundedClockAtom_hasDerivAt (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (H : HistoryTree k) (σ : Fin k → SourceSpin D) (j : ℕ) (G : OriginalTree k)
    (sameMeets : ∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
      meetLevel ((sourceMesh H.original).tree H.original j).level
        (((sourceMesh H.original).tree H.original j).labels i) (((sourceMesh H.original).tree H.original j).labels l))
    (support : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i)))
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    let M := sourceMesh H.original
    let R := fun x => M.row (compensatingOnlyRow D ζ color x) j
    let base := fun i => rowGaussianInput (R 1) (G.level (i+1)) (G.level i)
    let gain := fun i => finiteStateClockRankOne (probeSite D color) (finiteClockSiteFeature (probeSite D color))
      (incidentVariance D * (extendedMean D (G.level i)-extendedMean D (G.level (i+1))))
    let L := fun t i => finiteStateGaussianSumMap (base i) (Real.sqrt t • gain i)
    let A := fun i => finiteStateGaussianSumMap (base i) (gain i)
    let a := fun i => Paper.parisiCDF (R 1).μ (G.level (i+1))
    let P := sourceSpinAtomV4 D σ
    HasDerivAt (fun x => rootNormalizer (R x) * rowTestValue D (R x) (M.tree H.original j) P)
      (-(clockWholeProductTrace G.tree (rowEnergy (R 1) 0 0) a (R 1).s L A (rowBondGaussianInput (R 1))
        (Sum.elim (fun _ => false) (fun _ => true)) (finiteProfileLabeledTestV4 D G P) (1-u))) u := by
  intro M R base gain L A a P
  let B := rowBondGaussianInput (R 1)
  let V := rowEnergy (R 1) 0 0
  let b : Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2) → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let Q := finiteProfileLabeledTestV4 D G P
  have hrow (x : ℝ) : AdmissibleRow (R x) :=
    admissible_rounded _ (PartialVarianceDirection.clock.admissible D K tag domain ζ color x) M j
  have ha (i : ℕ) : 0 < a i := (hrow 1).1.1.trans_le
    (scalarFloor_cdf_lower (hrow 1).2.1 (G.level (i+1)).property.1)
  have ht : 1-u ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  obtain ⟨l,r,hl,hr,hr₁,hPot⟩ := expSmooth_movingCascade V a ha base gain G.depth ht
  have hQ : Measurable Q := (show Measurable P from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy
      (genealogySpinAddress G.tree (G.labels i)))
  have hB (τ : FiniteCascadeGenealogy.Samples (SourceSpin D) G.tree.asGenealogy) : |Q τ| ≤ 1 := by
    unfold Q finiteProfileLabeledTestV4 P sourceSpinAtomV4
    split <;> simp
  have hL (x : ℝ) (_ : x ∈ Ioo l r) (i : ℕ) : L x i =
      (A i).comp (finiteGaussianDiagonal (fun p => if b p then Real.sqrt x else 1)) := by
    apply ContinuousLinearMap.ext
    intro z
    have hb₀ : (fun p => if b p then Real.sqrt x else 1) =
        Sum.elim (fun _ : Fin ((D.N-1)+2) => 1) (fun _ : Fin ((D.N-1)+2) => Real.sqrt x) := by
      funext p
      cases p <;> simp [b]
    rw [hb₀]
    simp only [A,L,ContinuousLinearMap.comp_apply,finiteStateGaussianSumMap_apply,
      finiteGaussianLeft_diagonal,finiteGaussianRight_diagonal,smul_apply]
    congr 1
    · congr 1
      ext p
      simp
    · rw [← map_smul]
      congr 1
  have h := clockWholeProductHeat_finiteTree V a (fun i => (ha i).le) (R 1).s G.tree L A B b Q
    hQ 1 zero_le_one hB l r (1-u) hl hr₁.le hr hL hPot
  have hθ : HasDerivAt (fun x : ℝ => 1-x) (-1) u := by
    simpa only [id_eq] using ((hasDerivAt_id u).const_sub (1:ℝ))
  have hd := h.comp u hθ
  rw [mul_neg_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
  have h' : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
  have hSplit := roundedClockNumerator_eq_splitV5 D K tag domain ζ color M j G P support h'
  have he (i : ℕ) : finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) x = L (1-x) i := by
    apply ContinuousLinearMap.ext
    intro z
    rw [finiteClockSplitFieldMap_applyV5 D ζ color _ _ hx.2.le]
    rfl
  change rootNormalizer (R x)*rowTestValue D (R x) G P =
    finiteGaussianSpinNumeratorV4 V a
      (fun i => finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) x)
      (R 1).s G.tree B Q at hSplit
  rw [funext he] at hSplit
  rw [← rowTestValue_eq_of_labelled_meetsV4 D (R x) (hrow x) G _ P sameMeets, hSplit]
  rfl

end SKUpper.Route.MarkedHeat
