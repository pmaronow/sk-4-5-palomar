module
public import SKUpper.Assemblies.II.ArbitraryFiniteSKTail
public import QuantitativePaper.VectorRestartGridPathLaw
public import QuantitativePaper.VectorProfilePosteriorMomentLaw
public import QuantitativePaper.VectorNoiseRestartConditional
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon
open scoped NNReal ContDiff BigOperators
namespace SKUpper
open QuantitativePaper QuantitativeFollowup SpinGlass SpinGlass.Targets
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 128
variable {n k : ℕ}

private theorem vectorRestart_scheme_cell_drift (hn : 0 < n)
    (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap) (p : Couplings n×ℝ) (x : Field n)
    (i : ℕ) (hi : i≤k+1) (r : ℝ≥0)
    (hr : (q:ℝ)+(r:ℝ)∈Ioo
      (s.q i)
      (s.q (i+1)))
    (sample : VectorDisorderBrownianSample n) :
    vectorAdditiveDrift
      (vectorRestartDriftData (Paper.parisiSchemeMeasure s) β t ht.le q p)
      (Real.sqrt ((1-t)*β^2)) x (vectorRestartHorizon q) r sample=
      ((1-t)*β^2) •
        (s.m i • gradient
          (vectorColeHopfStep (((1-t)*β^2)*
            (s.q (i+1)-((q:ℝ)+r)))
            (s.m i)
            (vectorRecursion s
              β t p (k+1-i)))
          (vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le q p x r sample)) := by
  let ν:=Paper.parisiSchemeMeasure s
  have hr1 : (q:ℝ)+(r:ℝ)≤1:=hr.2.le.trans (s.q_le_one (by omega))
  have hrr : r≤vectorRestartHorizon q:=by
    rw [←NNReal.coe_le_coe,vectorRestartHorizon,Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
    linarith
  rw [vectorAdditiveDrift,ite_eq_left hrr]
  change vectorMeasureDrift ν β t ht.le ((q:ℝ).toNNReal+r) p
    (vectorRestartState ν β t ht.le q p x r sample)=_
  unfold vectorMeasureDrift
  rw [NNReal.coe_add,Real.coe_toNNReal (q:ℝ) q.property.1,
    vectorMeasureGradient_scheme_eq_finite hn s β t hβ ht]
  have hCDF : Paper.parisiCDF ν ((q:ℝ)+r)=s.m i :=
    Paper.parisiCDF_scheme_cell s hi ⟨hr.1.le,hr.2⟩
  rw [hCDF]
  rw [projIcc_of_mem _ ⟨add_nonneg q.property.1 r.coe_nonneg,hr1⟩,
    vectorTailRecursion_eq_finiteCell s β t ((q:ℝ)+r) p i hi ⟨hr.1.le,hr.2.le⟩]
  simp only [smul_smul]
  rfl

private theorem vectorRestart_scheme_cell_backward_identity (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n×ℝ) (x : Field n) (i : ℕ) (hi : i≤k+1)
    (v : ℝ) (hv : v∈Icc
      (s.q i)
      (s.q (i+1)))
    (hqv : (q:ℝ)≤v) {G : VectorParameter n→ℝ} (hG : VectorBoundedC3 G)
    (Z : VectorDisorderBrownianSample n→ℝ)
    (hZ : Measurable[vectorBrownianFiltration n (v-(q:ℝ)).toNNReal] Z)
    (C : ℝ≥0) (hC : ∀ sample,‖Z sample‖≤C) :
    Integrable (fun sample=>Z sample*(G (p,
        vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le q p x
          ((s.q (i+1)-(q:ℝ)).toNNReal) sample)-
      vectorStepResponse (((1-t)*β^2)*
        (s.q (i+1)-v))
        (s.m i)
        (vectorRecursion s
          β t p (k+1-i)) (fun y=>G (p,y))
        (vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le q p x
          ((v-(q:ℝ)).toNNReal) sample))) (vectorDisorderBrownianMeasure n) ∧
    (∫ sample,Z sample*(G (p,
        vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le q p x
          ((s.q (i+1)-(q:ℝ)).toNNReal) sample)-
      vectorStepResponse (((1-t)*β^2)*
        (s.q (i+1)-v))
        (s.m i)
        (vectorRecursion s
          β t p (k+1-i)) (fun y=>G (p,y))
        (vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le q p x
          ((v-(q:ℝ)).toNNReal) sample)) ∂vectorDisorderBrownianMeasure n)=0 := by
  let ν:=Paper.parisiSchemeMeasure s
  let a:ℝ≥0:=(v-(q:ℝ)).toNNReal
  let Q:ℝ≥0:=(s.q (i+1)-(q:ℝ)).toNNReal
  have ha : (a:ℝ)=v-(q:ℝ):=Real.coe_toNNReal _ (sub_nonneg.mpr hqv)
  have hQ : (Q:ℝ)=s.q (i+1)-(q:ℝ):=Real.coe_toNNReal _
    (sub_nonneg.mpr (hqv.trans hv.2))
  have haQ : a≤Q:=by rw [←NNReal.coe_le_coe,ha,hQ];linarith [hv.2]
  have hcpos : 0<(1-t)*β^2:=mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ)
  let data:=(vectorRecursionJointResponseData s β t (k+1-i) hG).fieldData p
  have hh:=vector_jointResponse_endpoint_martingale_past data.fixedParameter
    (vectorItoCharacteristics_vectorRestartState ν β t ht.le q p x)
    (Real.sq_sqrt hcpos.le) hcpos a Q haQ
    (fun r hr sample=>by
      have hphysical : (q:ℝ)+(r:ℝ)∈Ioo (s.q i) (s.q (i+1)):=by
        have hleft : (a:ℝ)<r:=hr.1
        have hright : (r:ℝ)<Q:=hr.2
        rw [ha] at hleft
        rw [hQ] at hright
        constructor <;> linarith [hv.1]
      have hd:=vectorRestart_scheme_cell_drift hn s β t hβ ht q p x i hi r hphysical sample
      have hvar : ((1-t)*β^2)*((Q:ℝ)-r)=
          ((1-t)*β^2)*(s.q (i+1)-((q:ℝ)+r)):=by rw [hQ];ring
      rw [hvar]
      exact hd)
    Z hZ C hC
  have hvariance : ((1-t)*β^2)*((Q:ℝ)-(a:ℝ))=
      ((1-t)*β^2)*(s.q (i+1)-v):=by rw [ha,hQ];ring
  simpa only [vectorJointResponse,hvariance,data,VectorResponseTestData.fixedParameter] using hh

def vectorRestartSchemeElapsed (s : RSBScheme k) (q : Paper.Overlap)
    (i : ℕ) : ℝ≥0:=
  (max (q:ℝ) (s.q i)-(q:ℝ)).toNNReal

def vectorRestartSchemeJointState (s : RSBScheme k) (β t : ℝ) (ht : t≤1)
    (q : Paper.Overlap) (p : Couplings n×ℝ) (x : Field n) (i : ℕ)
    (sample : VectorDisorderBrownianSample n) : VectorState n:=
  vectorRestartJointState (Paper.parisiSchemeMeasure s) β t ht q p x
    (vectorRestartSchemeElapsed s q i) sample

def vectorRestartSchemeKernel (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (i : ℕ) : Kernel (VectorState n) (VectorState n):=
  vectorProfileKernel (vectorClampedScheme s
    q q.property) β t (i+1)

instance vectorRestartSchemeKernel_markov (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (i : ℕ) : IsMarkovKernel (vectorRestartSchemeKernel (n:=n) s β t q i):=by
  unfold vectorRestartSchemeKernel
  exact vectorProfileKernel_markov _ β t _

theorem adapted_vectorRestartSchemeJointState (s : RSBScheme k) (β t : ℝ)
    (ht : t≤1) (q : Paper.Overlap) (p : Couplings n×ℝ) (x : Field n) (i : ℕ) :
    Measurable[vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i)]
      (vectorRestartSchemeJointState s β t ht q p x i):=
  measurable_const.prodMk (stronglyAdapted_vectorRestartState _ β t ht q p x _).measurable

theorem measurable_vectorRestartSchemeJointState (s : RSBScheme k) (β t : ℝ)
    (ht : t≤1) (q : Paper.Overlap) (p : Couplings n×ℝ) (x : Field n) (i : ℕ) :
    Measurable (vectorRestartSchemeJointState s β t ht q p x i):=
  (adapted_vectorRestartSchemeJointState s β t ht q p x i).mono
    ((vectorBrownianFiltration n).le _) le_rfl

private theorem vectorRestartSchemeKernel_response (s : RSBScheme k) (β t : ℝ)
    (q : Paper.Overlap) (i : ℕ) (hi : i≤k+1)
    {G : VectorParameter n→ℝ} (hG : VectorBoundedC3 G) (z : VectorState n) :
    (∫y,G y∂vectorRestartSchemeKernel s β t q i z)=
      vectorStepResponse (((1-t)*β^2)*
        (max (q:ℝ) (s.q (i+1))-
          max (q:ℝ) (s.q i)))
        (s.m i)
        (vectorTailRecursion s β t q z.1
          (k+1-i)) (fun y=>G (z.1,y)) z.2 := by
  have he:=vectorProfileKernel_jointResponse (vectorClampedScheme s q q.property)
    β t (i+1) (by omega) hG z
  rw [show k+2-(i+1)=k+1-i by omega] at he
  rw [vectorClampedScheme_overlap_succ,vectorClampedScheme_overlap_succ,
    vectorClampedScheme_mass_succ] at he
  dsimp only [vectorJointResponse] at he
  rw [←vectorTailRecursion_eq_clamped s β t q q.property z.1 (by omega)] at he
  exact he

private theorem vectorRestartScheme_backward_identity (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n×ℝ) (x : Field n) (i : ℕ) (hi : i≤k+1)
    {G : VectorParameter n→ℝ} (hG : VectorBoundedC3 G)
    (Z : VectorDisorderBrownianSample n→ℝ)
    (hZ : Measurable[vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i)] Z)
    (C : ℝ≥0) (hC : ∀sample,‖Z sample‖≤C) :
    Integrable (fun sample=>Z sample*(G (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample)-
      ∫y,G y∂vectorRestartSchemeKernel s β t q i
        (vectorRestartSchemeJointState s β t ht.le q p x i sample))) (vectorDisorderBrownianMeasure n) ∧
    (∫sample,Z sample*(G (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample)-
      ∫y,G y∂vectorRestartSchemeKernel s β t q i
        (vectorRestartSchemeJointState s β t ht.le q p x i sample))∂vectorDisorderBrownianMeasure n)=0 := by
  by_cases hsmall : s.q (i+1)≤(q:ℝ)
  · have hsmall0 : s.q i≤(q:ℝ):=(s.q_mono i (by omega)).trans hsmall
    have he (sample:VectorDisorderBrownianSample n) :
        G (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample)-
          ∫y,G y∂vectorRestartSchemeKernel s β t q i
            (vectorRestartSchemeJointState s β t ht.le q p x i sample)=0:=by
      rw [vectorRestartSchemeKernel_response s β t q i hi hG]
      simp only [vectorRestartSchemeJointState,vectorRestartJointState,vectorRestartSchemeElapsed,
        max_eq_left hsmall,max_eq_left hsmall0,sub_self,Real.toNNReal_zero,
        mul_zero,vectorStepResponse_zero,vectorRestartState_zero]
    have hz : (fun sample=>Z sample*(G (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample)-
      ∫y,G y∂vectorRestartSchemeKernel s β t q i
        (vectorRestartSchemeJointState s β t ht.le q p x i sample)))=(fun _=>0):=by
      funext sample
      rw [he,mul_zero]
    rw [hz]
    exact ⟨integrable_const 0,by simp⟩
  · have hlarge : (q:ℝ)<s.q (i+1):=lt_of_not_ge hsmall
    let v:ℝ:=max (q:ℝ) (s.q i)
    have hv : v∈Icc (s.q i) (s.q (i+1)):=
      ⟨le_max_right _ _,max_le hlarge.le (s.q_mono i (by omega))⟩
    have hqv : (q:ℝ)≤v:=le_max_left _ _
    have hh:=vectorRestart_scheme_cell_backward_identity hn s β t hβ ht q p x i hi v hv hqv hG
      Z hZ C hC
    have hprefix (y:Field n) : vectorTailRecursion s β t q p (k+1-i) y=
        vectorRecursion s β t p (k+1-i) y:=by
      rw [vectorTailRecursion_prefix_of_le s β t q p (by omega)]
      simpa only [show k+2-(k+1-i)=i+1 by omega] using hlarge.le
    have hf : vectorTailRecursion s β t q p (k+1-i)=
        vectorRecursion s β t p (k+1-i):=funext hprefix
    dsimp only [v] at hh
    simp only [vectorRestartSchemeKernel_response s β t q i hi hG,
      vectorRestartSchemeJointState,vectorRestartJointState,vectorRestartSchemeElapsed,
      max_eq_right hlarge.le,hf]
    exact hh

private theorem vectorRestartScheme_kernel_pairing (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n×ℝ) (x : Field n) (i : ℕ) (hi : i≤k+1)
    {G : VectorParameter n→ℝ} (hG : VectorBoundedC3 G)
    (Z : VectorDisorderBrownianSample n→ℝ)
    (hZ : Measurable[vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i)] Z)
    (C : ℝ≥0) (hC : ∀sample,‖Z sample‖≤C) :
    (∫sample,Z sample*G (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample)
      ∂vectorDisorderBrownianMeasure n)=
      ∫sample,Z sample*(∫y,G y∂vectorRestartSchemeKernel s β t q i
        (vectorRestartSchemeJointState s β t ht.le q p x i sample))
        ∂vectorDisorderBrownianMeasure n := by
  have hZg:=hZ.mono ((vectorBrownianFiltration n).le _) le_rfl
  have hg:Measurable G:=hG.regularity.continuous.measurable
  have hgb:∀y,‖G y‖≤hG.bounds 0:=fun y=>by
    simpa only [norm_iteratedFDeriv_zero] using hG.jets 0 (by omega) y
  have hleft:Integrable (fun sample=>Z sample*G
      (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample))
      (vectorDisorderBrownianMeasure n):=by
    apply (integrable_const ((C:ℝ)*hG.bounds 0)).mono'
      (hZg.mul (hg.comp (measurable_vectorRestartSchemeJointState s β t ht.le q p x _))).aestronglyMeasurable
    exact .of_forall fun sample=>by
      simp only [Pi.mul_apply,Function.comp_apply]
      rw [norm_mul]
      exact mul_le_mul (hC sample) (hgb _) (norm_nonneg _) C.coe_nonneg
  have hkernel:=stronglyMeasurable_kernelObservable
    (vectorRestartSchemeKernel (n:=n) s β t q i) G hg
  have hright:Integrable (fun sample=>Z sample*(∫y,G y∂vectorRestartSchemeKernel s β t q i
      (vectorRestartSchemeJointState s β t ht.le q p x i sample)))
      (vectorDisorderBrownianMeasure n):=by
    apply (integrable_const ((C:ℝ)*hG.bounds 0)).mono'
      (hZg.mul (hkernel.measurable.comp
        (measurable_vectorRestartSchemeJointState s β t ht.le q p x i))).aestronglyMeasurable
    exact .of_forall fun sample=>by
      simp only [Pi.mul_apply,Function.comp_apply]
      rw [norm_mul]
      exact mul_le_mul (hC sample)
        (by
          simpa using norm_integral_le_of_norm_le_const
            (μ:=vectorRestartSchemeKernel s β t q i
              (vectorRestartSchemeJointState s β t ht.le q p x i sample))
            (Filter.Eventually.of_forall hgb)) (norm_nonneg _) C.coe_nonneg
  have he:=(vectorRestartScheme_backward_identity hn s β t hβ ht q p x i hi hG Z hZ C hC).2
  simp_rw [mul_sub] at he
  rw [integral_sub hleft hright] at he
  exact sub_eq_zero.mp he

theorem vectorRestartScheme_restricted_transition_law (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n×ℝ) (x : Field n) (i : ℕ) (hi : i≤k+1)
    (A : Set (VectorDisorderBrownianSample n))
    (hA : MeasurableSet[vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i)] A) :
    ((vectorDisorderBrownianMeasure n).restrict A).map
      (vectorRestartSchemeJointState s β t ht.le q p x (i+1))=
      (vectorRestartSchemeKernel s β t q i) ∘ₘ
        ((vectorDisorderBrownianMeasure n).restrict A).map
          (vectorRestartSchemeJointState s β t ht.le q p x i) := by
  apply restricted_transitionLaw_of_weighted_fourier
    (vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i))
    (vectorDisorderBrownianMeasure n) ((vectorBrownianFiltration n).le _) _ _
    (measurable_vectorRestartSchemeJointState s β t ht.le q p x i)
    (measurable_vectorRestartSchemeJointState s β t ht.le q p x (i+1))
    (vectorRestartSchemeKernel s β t q i) ?_ ?_ A hA
  · intro L Z hZ hb
    exact vectorRestartScheme_kernel_pairing hn s β t hβ ht q p x i hi (vectorCosineTestData L)
      Z hZ 1 (by simpa only [NNReal.coe_one] using hb)
  · intro L Z hZ hb
    exact vectorRestartScheme_kernel_pairing hn s β t hβ ht q p x i hi (vectorSineTestData L)
      Z hZ 1 (by simpa only [NNReal.coe_one] using hb)

def vectorRestartSchemeHistory (s : RSBScheme k) (β t : ℝ) (ht : t≤1)
    (q : Paper.Overlap) (p : Couplings n×ℝ) (x : Field n) (N : ℕ)
    (sample : VectorDisorderBrownianSample n) : FiniteHistory (VectorState n) N:=
  historySample (vectorRestartJointState (Paper.parisiSchemeMeasure s)
    β t ht q p x) (vectorRestartSchemeElapsed s q) N sample

private theorem vectorRestartSchemeHistory_law (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n×ℝ) (x : Field n) (N : ℕ) (hN : N≤k+2) :
    (vectorDisorderBrownianMeasure n).map (vectorRestartSchemeHistory s β t ht.le q p x N)=
      finiteHistoryLaw (Measure.dirac (p,x)) (vectorRestartSchemeKernel s β t q) N := by
  let ν:=Paper.parisiSchemeMeasure s
  have he:=historySample_law_of_restricted_up_to
    (vectorDisorderBrownianMeasure n) (vectorBrownianFiltration n)
    (vectorRestartJointState ν β t ht.le q p x)
    (adapted_vectorRestartJointState ν β t ht.le q p x)
    (vectorRestartSchemeElapsed s q) (k+2)
    (fun a b hab hb=>Real.toNNReal_le_toNNReal (sub_le_sub_right
      (max_le_max_left (q:ℝ) (s.q_mono'
        b hb a hab)) _))
    (vectorRestartSchemeKernel s β t q) (fun _=>inferInstance)
    (fun i hi A hA=>vectorRestartScheme_restricted_transition_law hn s β t hβ ht q p x i
      (by omega) A hA) N hN
  have hzero:vectorRestartSchemeElapsed s q 0=0:=by
    unfold vectorRestartSchemeElapsed
    rw [s.q_zero,
      max_eq_left q.property.1,sub_self,Real.toNNReal_zero]
  have hinit:(vectorDisorderBrownianMeasure n).map
      (vectorRestartJointState ν β t ht.le q p x 0)=Measure.dirac (p,x):=by
    have hf:vectorRestartJointState ν β t ht.le q p x 0=(fun _=>(p,x)):=by
      funext sample
      simp [vectorRestartJointState,vectorRestartState_zero]
    rw [hf]
    simp
  rw [hzero,hinit] at he
  exact he

theorem vectorRestartScheme_full_history_law (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n×ℝ) (x : Field n) :
    (vectorDisorderBrownianMeasure n).map
      (vectorRestartSchemeHistory s β t ht.le q p x (k+2))=
      vectorTailFieldLaw (vectorClampedScheme s
        q q.property) β t p x (k+2) := by
  rw [vectorRestartSchemeHistory_law hn s β t hβ ht q p x _ le_rfl]
  unfold vectorTailFieldLaw
  have hh:k+3-(k+2)=1:=by omega
  rw [hh]
  congr 1
  funext i
  unfold vectorRestartSchemeKernel
  rw [Nat.add_comm 1 i]

theorem vectorRestartScheme_transition_condExp (hn : 0 < n) (s : RSBScheme k) (β t : ℝ)
    (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (i : ℕ) (hi : i≤k+1)
    (F : VectorState n→ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x,‖F x‖≤B) :
    (vectorDisorderBrownianMeasure n)[
      (fun sample=>F (vectorRestartSchemeJointState s β t ht.le q p x (i+1) sample)) |
      vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i)]=ᵐ[vectorDisorderBrownianMeasure n]
      fun sample=>∫ y,F y ∂vectorRestartSchemeKernel s β t q i
        (vectorRestartSchemeJointState s β t ht.le q p x i sample) := by
  exact FourPapersCommon.condExp_kernel_of_restricted_transitionLaw
    (vectorBrownianFiltration n (vectorRestartSchemeElapsed s q i)) (vectorDisorderBrownianMeasure n)
    ((vectorBrownianFiltration n).le _) _ _
    (adapted_vectorRestartSchemeJointState s β t ht.le q p x i).stronglyMeasurable
    (measurable_vectorRestartSchemeJointState s β t ht.le q p x (i+1)) (vectorRestartSchemeKernel s β t q i)
    (vectorRestartScheme_restricted_transition_law hn s β t hβ ht q p x i hi) F hF B hB

theorem scheme_endpointMean_eq_clampedBackwardMean (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap)
    (p : Couplings n × ℝ) (x : Field n) (v : QuantitativePaper.Configuration n → ℝ) :
    (∫ σ, v σ ∂cavityVectorEndpointSpinKernel
      (Paper.parisiSchemeMeasure s) β t ht.le q (p,x)) =
      vectorBackwardMean (vectorClampedScheme s q q.property) β t v 1 (p,x) := by
  let S := vectorClampedScheme s q q.property
  let ν := Paper.parisiSchemeMeasure s
  let J := k+2
  let R := vectorRestartHorizon q
  let f : VectorState n → ℝ := fun z => terminalMean (vectorTerminalExponent n β t z.1 z.2) v
  let h := vectorRestartSchemeHistory s β t ht.le q p x J
  let F : FiniteHistory (VectorState n) J → ℝ := fun z => f (z (Fin.last J))
  have hf : Measurable f := (continuous_vectorTerminalMean_joint β t v).measurable
  rw [cavityVectorEndpointSpinKernel_mean]
  have hfresh := integral_vectorNoiseRestartStatePath_eq_fresh
    (vectorMeasureDriftData ν β t ht.le) (Real.sqrt ((1-t)*β^2)) q p x R le_rfl
    (fun y => f (p,y)) (hf.comp (measurable_const.prodMk measurable_id))
  have hR : (R:ℝ) = 1-(q:ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)
  rw [hR] at hfresh
  change (∫ W, f (p,vectorNoiseRestartStatePath (vectorMeasureDriftData ν β t ht.le)
      (Real.sqrt ((1-t)*β^2)) q ((p,x),W) (1-(q:ℝ))) ∂vectorWienerMeasure n) = _
  rw [hfresh]
  have hj : s.q J = 1 := s.q_top
  have htime : vectorRestartSchemeElapsed s q J = R := by
    change (max (q:ℝ) (s.q J)-(q:ℝ)).toNNReal = _
    rw [hj, max_eq_right q.property.2]
    rfl
  have hend (sample : VectorDisorderBrownianSample n) :
      f (p,vectorRestartState ν β t ht.le q p x R sample) = F (h sample) := by
    change _ = f (vectorRestartJointState ν β t ht.le q p x
      (vectorRestartSchemeElapsed s q J) sample)
    rw [htime]
    rfl
  change (∫ sample, f (p,vectorRestartState ν β t ht.le q p x R sample) ∂vectorDisorderBrownianMeasure n) = _
  simp_rw [hend]
  have hh : Measurable h := measurable_historySample _
    (fun r => (adapted_vectorRestartJointState ν β t ht.le q p x r).mono
      ((vectorBrownianFiltration n).le _) le_rfl) _ _
  have hmap := integral_map (μ := vectorDisorderBrownianMeasure n) hh.aemeasurable
    (f := F) (hf.comp (measurable_pi_apply (Fin.last J))).aestronglyMeasurable
  change (∫ z, F z ∂(vectorDisorderBrownianMeasure n).map h) = _ at hmap
  rw [vectorRestartScheme_full_history_law hn s β t hβ ht q p x] at hmap
  rw [← hmap]
  have hp : Integrable (fun z : FiniteHistory (VectorState n) J × QuantitativePaper.Configuration n => v z.2)
      (vectorTailPosteriorLaw S β t p x J) :=
    Integrable.of_bound ((measurable_of_finite v).comp measurable_snd).aestronglyMeasurable
      (∑ σ, ‖v σ‖) (.of_forall fun z =>
        Finset.single_le_sum (fun σ _ => norm_nonneg (v σ)) (Finset.mem_univ z.2))
  have hpost : (∫ z, v z.2 ∂vectorTailPosteriorLaw S β t p x J) =
      ∫ z, F z ∂vectorTailFieldLaw S β t p x J := by
    rw [vectorTailPosteriorLaw, Measure.integral_compProd hp]
    apply integral_congr_ae
    filter_upwards with z
    change (∫ σ, v σ ∂terminalLaw
      (vectorTerminalExponent n β t (z (Fin.last J)).1 (z (Fin.last J)).2)) = _
    rw [integral_terminalLaw]
  rw [← hpost, integral_vectorTailPosteriorLaw_spin S β t p x J (by dsimp [S,J]; omega)]
  change vectorConditionalMean S β t p (fun _ => 0) v J 0 x = vectorBackwardMean S β t v 1 (p,x)
  unfold vectorBackwardMean
  rfl

end SKUpper
