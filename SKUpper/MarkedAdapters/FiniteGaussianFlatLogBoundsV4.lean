module
public import SKUpper.MarkedAdapters.FiniteGaussianLogWeightJetsV4
public import SKUpper.MarkedAdapters.FiniteGaussianCellRegularityV4
public import FourPapersCommon.ExponentialAffineChange

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology

set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper SpinGlass.AT

private structure LogEnvelope (Z : Type) [NormedAddCommGroup Z]
    (F : ℝ → Z → ℝ) (U : Set ℝ) : Prop where
  smooth : ∀ z, ContDiffOn ℝ ∞ (fun t => F t z) U
  bounded : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    (∀ t ∈ U, ∀ z, |F t z| ≤ C*(1+‖z‖)) ∧
    ∀ i ≤ 2, ∀ t ∈ U, ∀ z, ‖iteratedFDeriv ℝ i (fun x => F x z) t‖ ≤ C*Real.exp (R*‖z‖)

private theorem logEnvelope_congr {Z : Type} [NormedAddCommGroup Z] {F G : ℝ → Z → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (h : LogEnvelope Z F U) (he : ∀ t ∈ U, ∀ z, F t z = G t z) :
    LogEnvelope Z G U := by
  refine ⟨fun z => (h.smooth z).congr (fun t ht => (he t ht z).symm),?_⟩
  obtain ⟨C,R,hC,hR,hv,hj⟩ := h.bounded
  refine ⟨C,R,hC,hR,fun t ht z => (he t ht z) ▸ hv t ht z,?_⟩
  intro i hi t ht z
  have hEq : (fun x => F x z) =ᶠ[𝓝 t] (fun x => G x z) := by
    filter_upwards [hU.mem_nhds ht] with x hx using he x hx z
  rw [← (hEq.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hj i hi t ht z

private theorem logEnvelope_add {Z : Type} [NormedAddCommGroup Z] {F G : ℝ → Z → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hF : LogEnvelope Z F U) (hG : LogEnvelope Z G U) :
    LogEnvelope Z (fun t z => F t z + G t z) U := by
  refine ⟨fun z => (hF.smooth z).add (hG.smooth z),?_⟩
  obtain ⟨C,R,hC,hR,hF₀,hFj⟩ := hF.bounded
  obtain ⟨D,S,hD,hS,hG₀,hGj⟩ := hG.bounded
  refine ⟨C+D,R+S,add_nonneg hC hD,add_nonneg hR hS,?_,?_⟩
  · intro t ht z
    exact (abs_add_le _ _).trans ((add_le_add (hF₀ t ht z) (hG₀ t ht z)).trans_eq (by ring))
  · intro i hi t ht z
    have hFt := ((hF.smooth z).contDiffAt (hU.mem_nhds ht)).of_le (by simp : (i:ℕ∞ω) ≤ ∞)
    have hGt := ((hG.smooth z).contDiffAt (hU.mem_nhds ht)).of_le (by simp : (i:ℕ∞ω) ≤ ∞)
    rw [fun_iteratedFDeriv_add_apply hFt hGt]
    have hhR : Real.exp (R*‖z‖) ≤ Real.exp ((R+S)*‖z‖) := by gcongr; linarith
    have hhS : Real.exp (S*‖z‖) ≤ Real.exp ((R+S)*‖z‖) := by gcongr; linarith
    exact (norm_add_le _ _).trans
      ((add_le_add ((hFj i hi t ht z).trans (mul_le_mul_of_nonneg_left hhR hC))
        ((hGj i hi t ht z).trans (mul_le_mul_of_nonneg_left hhS hD))).trans_eq (by ring))

private theorem logEnvelope_mul_const {Z : Type} [NormedAddCommGroup Z] {F : ℝ → Z → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hF : LogEnvelope Z F U) (a : ℝ) :
    LogEnvelope Z (fun t z => a * F t z) U := by
  refine ⟨fun z => contDiffOn_const.mul (hF.smooth z),?_⟩
  obtain ⟨C,R,hC,hR,hF₀,hFj⟩ := hF.bounded
  refine ⟨|a| * C,R,mul_nonneg (abs_nonneg _) hC,hR,?_,?_⟩
  · intro t ht z
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF₀ t ht z) (abs_nonneg _)
  · intro i hi t ht z
    change ‖iteratedFDeriv ℝ i (fun v => a • F v z) t‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (((hF.smooth z).contDiffAt (hU.mem_nhds ht)).of_le (by simp)),
      norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hFj i hi t ht z) (abs_nonneg _)

private theorem logEnvelope_sub {Z : Type} [NormedAddCommGroup Z] {F G : ℝ → Z → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hF : LogEnvelope Z F U) (hG : LogEnvelope Z G U) :
    LogEnvelope Z (fun t z => F t z - G t z) U := by
  apply logEnvelope_congr hU (logEnvelope_add hU hF (logEnvelope_mul_const hU hG (-1)))
  intro t ht z
  ring

private theorem compactOperatorJetBound {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set ℝ} (hU : IsOpen U)
    (B : ℝ → Z →L[ℝ] E) (hB : ContDiffOn ℝ ∞ B U) (l u : ℝ) (hc : Icc l u ⊆ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ 2, ∀ t ∈ Icc l u, ‖iteratedFDeriv ℝ i B t‖ ≤ C := by
  classical
  choose M hM using fun i : Fin 3 =>
    (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hB hU (by simp : (i.val:ℕ∞ω) ≤ ∞)).mono hc)
  let C : ℝ := 1+∑ i : Fin 3, max 0 (M i)
  refine ⟨C,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => le_max_left 0 (M i)),?_⟩
  intro i hi t ht
  let j : Fin 3 := ⟨i,by omega⟩
  exact (hM j t ht).trans ((le_max_right 0 (M j)).trans
    ((Finset.single_le_sum (fun i _ => le_max_left 0 (M i)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)))

private theorem norm_iteratedFDeriv_pair_le {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ → E} {g : ℝ → Z} {i : ℕ} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (hg : ContDiffAt ℝ ∞ g t) :
    ‖iteratedFDeriv ℝ i (fun x => (f x,g x)) t‖ ≤
      ‖iteratedFDeriv ℝ i f t‖ + ‖iteratedFDeriv ℝ i g t‖ := by
  rw [iteratedFDeriv_prodMk hf hg (by simp)]
  let A := iteratedFDeriv ℝ i f t
  let B := iteratedFDeriv ℝ i g t
  change ‖A.prod B‖ ≤ ‖A‖+‖B‖
  apply ContinuousMultilinearMap.opNorm_le_bound (add_nonneg (norm_nonneg A) (norm_nonneg B))
  intro x
  change max ‖A x‖ ‖B x‖ ≤ (‖A‖+‖B‖)*(∏ j, ‖x j‖)
  exact max_le ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (norm_nonneg B)) (by positivity)))
    ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (norm_nonneg A)) (by positivity)))

private theorem potentialLogEnvelope {Z E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    (F : ℝ × E → ℝ) (hF : ExponentialSmoothOn F (U ×ˢ univ))
    (hLip : ∀ t ∈ U, LipschitzWith 1 (fun x => F (t,x)))
    (B : ℝ → Z →L[ℝ] E) (hB : ContDiffOn ℝ ∞ B U) :
    LogEnvelope Z (fun t z => F (t,B t z)) (Ioo l u) := by
  let W := Ioo l u
  let Q (z : Z) := fun t : ℝ => (t,B t z)
  have hQ (z : Z) : ContDiffOn ℝ ∞ (Q z) U := contDiffOn_id.prodMk (hB.clm_apply contDiffOn_const)
  have hv : W ⊆ U := Ioo_subset_Icc_self.trans hc
  have hF' : ContDiffOn ℝ ∞ F (U ×ˢ univ) := fun p hp => (hF.smooth p hp).contDiffWithinAt
  refine ⟨fun z => hF'.comp ((hQ z).mono hv) (fun t ht => ⟨hv ht,mem_univ _⟩),?_⟩
  obtain ⟨C,hC,hCj⟩ := compactOperatorJetBound hU B hB l u hc
  obtain ⟨C₀,hC₀⟩ := (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn
    (hF'.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hc ht,mem_univ (0:E)⟩))
  obtain ⟨K,R,hK,hR,hFj⟩ := hF.common_bound 2
  let N := |l|+|u|
  let A := max 1 (max 0 C₀+C)
  let E₀ := (2:ℝ)*K*Real.exp (R*N)*(1+C)^2
  let D := max A E₀
  have hD : 0 ≤ D := (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨D,R*C+2,hD,by positivity,?_,?_⟩
  · intro t ht z
    have hOp : ‖B t‖ ≤ C := by simpa only [norm_iteratedFDeriv_zero] using hCj 0 (by omega) t (Ioo_subset_Icc_self ht)
    have hf₀ : |F (t,0)| ≤ max 0 C₀ := by
      have hb : |F (t,0)| ≤ C₀ := by
        simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs] using (hC₀ t (Ioo_subset_Icc_self ht))
      exact hb.trans (le_max_right _ _)
    have hFl := (hLip t (hv ht)).norm_sub_le (B t z) 0
    rw [Real.norm_eq_abs,NNReal.coe_one,one_mul,sub_zero] at hFl
    have hd := abs_add_le (F (t,B t z)-F (t,0)) (F (t,0))
    rw [sub_add_cancel] at hd
    have hn : ‖B t z‖ ≤ C*‖z‖ := (B t).le_opNorm z |>.trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
    apply (hd.trans (add_le_add (hFl.trans hn) hf₀)).trans
    have hx : max 0 C₀ ≤ D := (le_add_of_nonneg_right (zero_le_one.trans hC)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
    have hy : C ≤ D := (le_add_of_nonneg_left (le_max_left _ _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
    nlinarith [mul_le_mul_of_nonneg_right hy (norm_nonneg z)]
  · intro i hi t ht z
    have hQpt : Q z t ∈ U ×ˢ (univ : Set E) := ⟨hv ht,mem_univ _⟩
    have htC : t ∈ Icc l u := Ioo_subset_Icc_self ht
    have htn : |t| ≤ N := abs_le.mpr ⟨by dsimp [N]; linarith [ht.1,neg_abs_le l,abs_nonneg u],
      by dsimp [N]; linarith [ht.2,le_abs_self u,abs_nonneg l]⟩
    have hB0 : ‖B t‖ ≤ C := by simpa only [norm_iteratedFDeriv_zero] using hCj 0 (by omega) t htC
    have hQv : ‖Q z t‖ ≤ N + C*‖z‖ := by
      change ‖(t,B t z)‖ ≤ _
      rw [Prod.norm_def,Real.norm_eq_abs]
      refine max_le (htn.trans (le_add_of_nonneg_right (by positivity))) ?_
      exact ((B t).le_opNorm z |>.trans (mul_le_mul_of_nonneg_right hB0 (norm_nonneg _))).trans
        (le_add_of_nonneg_left (by dsimp [N];positivity))
    let Ez := Real.exp ‖z‖
    have hEz : 1 ≤ Ez := Real.one_le_exp_iff.mpr (norm_nonneg _)
    have hbase : 1 ≤ (1+C)*Ez := one_le_mul_of_one_le_of_one_le (by linarith) hEz
    have hQB (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) :
        ‖iteratedFDeriv ℝ j (Q z) t‖ ≤ ((1+C)*Ez)^j := by
      let Lz : (Z →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E z
      have hLz : ‖Lz‖ ≤ ‖z‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        (fun M => (M.le_opNorm z).trans_eq (mul_comm _ _))
      have hBz : ContDiffAt ℝ ∞ (fun t => B t z) t :=
        ((hB.clm_apply contDiffOn_const).contDiffAt (hU.mem_nhds (hv ht)))
      have hBjet : ‖iteratedFDeriv ℝ j (fun t => B t z) t‖ ≤ ‖z‖*C :=
        (Lz.norm_iteratedFDeriv_comp_left
          (hB.contDiffAt (hU.mem_nhds (hv ht))) (by simp :
            (j:ℕ∞ω) ≤ ∞)).trans (mul_le_mul hLz (hCj j (hji.trans hi) t htC)
              (norm_nonneg _) (norm_nonneg _))
      have hId : ‖iteratedFDeriv ℝ j (fun x : ℝ => x) t‖ ≤ 1 := by
        have hj2 : j ≤ 2 := hji.trans hi
        interval_cases j
        · simp [norm_iteratedFDeriv_one]
        · have hId' : fderiv ℝ (fun x : ℝ => x) = fun _ => ContinuousLinearMap.id ℝ ℝ :=
            funext fun x => (hasFDerivAt_id x).fderiv
          rw [← norm_iteratedFDeriv_fderiv (n:=1), hId']
          simp [norm_iteratedFDeriv_one]
      have hPoly : ‖z‖+1 ≤ Ez := Real.add_one_le_exp _
      calc
        _ ≤ 1+‖z‖*C := (norm_iteratedFDeriv_pair_le contDiffAt_id hBz).trans (add_le_add hId hBjet)
        _ ≤ (1+C)*Ez := by
          nlinarith [mul_le_mul_of_nonneg_left hPoly (zero_le_one.trans hC)]
        _ ≤ _ := le_self_pow₀ hbase (by omega)
    have hFbound (j : ℕ) (hj : j ≤ i) :
        ‖iteratedFDeriv ℝ j F (Q z t)‖ ≤ K*Real.exp (R*(N+C*‖z‖)) :=
      (hFj j (hj.trans hi) _ hQpt).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hQv hR)) (zero_le_one.trans hK))
    have hj := DepthPaper.norm_iteratedFDeriv_comp_le_at (hF.smooth _ hQpt)
      ((hQ z).contDiffAt (hU.mem_nhds (hv ht))) i
      (K*Real.exp (R*(N+C*‖z‖))) ((1+C)*Ez) hFbound hQB
    have hiK : (i.factorial : ℝ) ≤ 2 := by exact_mod_cast Nat.factorial_le hi
    have hpow := pow_le_pow_right₀ hbase hi
    have hpos : 0 ≤ K*Real.exp (R*(N+C*‖z‖)) := by positivity
    apply hj.trans
    calc
      _ ≤ 2 * (K*Real.exp (R*(N+C*‖z‖))) * ((1+C)*Ez)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hiK hpos) hpow (by positivity) (by positivity)
      _ = E₀*Real.exp ((R*C+2)*‖z‖) := by
        dsimp [E₀,Ez]
        rw [mul_pow,← Real.exp_nat_mul,
          show R*(N+C*‖z‖) = R*N+(R*C)*‖z‖ by ring,
          show (R*C+2)*‖z‖ = (R*C)*‖z‖+(2:ℝ)*‖z‖ by ring,
          Real.exp_add,Real.exp_add]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem logEnvelope_const {Z : Type} [NormedAddCommGroup Z] (v : ℝ) (U : Set ℝ) :
    LogEnvelope Z (fun _ _ => v) U := by
  refine ⟨fun _ => contDiffOn_const,|v|,0,abs_nonneg _,le_rfl,?_,?_⟩
  · intro t ht z
    exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg z)))
  · intro i hi t ht z
    by_cases h : i = 0
    · subst i
      simp [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    · simp [iteratedFDeriv_const_of_ne h]

private theorem logEnvelope_projection {S Z : Type} [Fintype S]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (σ : S)
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    (B : ℝ → Z →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U) :
    LogEnvelope Z (fun t z => B t z σ) (Ioo l u) := by
  let E := FiniteStateField S
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj σ
  let M := A.comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    change ‖x σ‖ ≤ 1*‖x‖
    simpa only [one_mul] using PiLp.norm_apply_le x σ)
  have hLip (t : ℝ) (ht : t ∈ U) : LipschitzWith 1 (fun x : E => M (t,x)) := by
    change LipschitzWith 1 (A : E → ℝ)
    exact A.lipschitzWith.weaken (NNReal.coe_le_coe.mp hA)
  have hM : ExponentialSmoothOn (M : ℝ × E → ℝ) (U ×ˢ univ) := by
    refine ⟨fun _ _ => M.contDiff.contDiffAt,?_⟩
    intro n
    refine ⟨‖M‖,1,norm_nonneg _,zero_le_one,?_⟩
    intro p _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero,one_mul]
      exact (M.le_opNorm p).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ‖p‖)) (norm_nonneg _))
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hMf : fderiv ℝ (M : ℝ × E → ℝ) = fun _ => M := funext fun p => M.fderiv
      rw [← norm_iteratedFDeriv_fderiv, hMf]
      cases n with
      | zero => simpa only [norm_iteratedFDeriv_zero,one_mul,mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (norm_nonneg p)) (norm_nonneg M)
      | succ n =>
        simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),one_mul,
          Pi.zero_apply,norm_zero] using mul_nonneg (norm_nonneg M) (Real.exp_nonneg ‖p‖)
  exact potentialLogEnvelope hU l u hc M hM hLip B hB

private theorem referenceTreeEnvelope
    {S I Z : Type} [Fintype S] [Fintype I] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ ∞ (fun t => L t j) U)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (B : ℝ → Z →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U)
    (z : Z →L[ℝ] FiniteStateGaussianInput (GaussianCoordinateIndex I T)) (σ : TerminalSpins S T) :
    LogEnvelope Z (fun t x => finiteCascadeTreeLogDensity V a (L t) T (B t x)
      (finiteCascadeTreeReferenceFlatRecord (L t) T (B t x) (z x,σ))) (Ioo l u) := by
  have hW : IsOpen (Ioo l u) := isOpen_Ioo
  have hLip (j : ℕ) (t : ℝ) : LipschitzWith 1 (finiteStateGaussianTerminalCascade V a (L t) j) :=
    finiteStateGaussianTerminalCascade_lipschitz V a ha (L t) j
  induction T generalizing B with
  | leaf =>
    exact logEnvelope_sub hW
      (logEnvelope_add hW (logEnvelope_projection σ hU l u hc B hB) (logEnvelope_const (V σ) _))
      (potentialLogEnvelope hU l u hc _ (hF 0 le_rfl) (fun t _ => hLip 0 t) B hB)
  | @advance j T ih =>
    let z₁ := (finiteGaussianLeft (I:=I) (J:=GaussianCoordinateIndex I T)).comp z
    let z₂ := (finiteGaussianRight (I:=I) (J:=GaussianCoordinateIndex I T)).comp z
    let Y := fun t => B t + (L t j).comp z₁
    have hY : ContDiffOn ℝ ∞ Y U := hB.add ((hL j (Nat.lt_succ_self j)).clm_comp contDiffOn_const)
    have hnext := potentialLogEnvelope hU l u hc _ (hF j (Nat.le_succ j))
      (fun t _ => hLip j t) Y hY
    have hinit := potentialLogEnvelope hU l u hc _ (hF (j+1) le_rfl)
      (fun t _ => hLip (j+1) t) B hB
    have hSub := ih (fun i hi => hL i (hi.trans (Nat.lt_succ_self j)))
      (fun i hi => hF i (hi.trans (Nat.le_succ j))) Y hY z₂ σ
    exact logEnvelope_add hW (logEnvelope_mul_const hW (logEnvelope_sub hW hnext hinit) (a j)) hSub
  | fork T U ihT ihU =>
    exact logEnvelope_add hW (ihT hL hF B hB (finiteGaussianLeft.comp z) σ.1)
      (ihU hL hF B hB (finiteGaussianRight.comp z) σ.2)

theorem finiteGaussianFlatLogWeight_boundsV4
    {S I J : Type} [Fintype S] [Fintype I] [Fintype J] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ ∞ (fun t => L t j) U)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (B : ℝ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U)
    (σ : TerminalSpins S T) :
    let F := fun t z => finiteGaussianFlatLogWeightV4 V a (L t) s T (B t) (z,σ)
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      (∀ t ∈ Ioo l u, ∀ z, |F t z| ≤ C*(1+‖z‖)) ∧
      ∀ i ≤ 2, ∀ t ∈ Ioo l u, ∀ z, ‖iteratedFDeriv ℝ i (fun x => F x z) t‖ ≤ C*Real.exp (R*‖z‖) := by
  let Z := FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)
  let E := FiniteStateField S
  let D := fun t => (B t).comp (finiteGaussianLeft (I:=J) (J:=GaussianCoordinateIndex I T))
  have hD : ContDiffOn ℝ ∞ D U := hB.clm_comp contDiffOn_const
  have hRoot := potentialLogEnvelope hU l u hc _ (hF d le_rfl)
    (fun t _ => finiteStateGaussianTerminalCascade_lipschitz V a ha (L t) d) D hD
  have hRecord := referenceTreeEnvelope V a ha L hU l u hc T hL hF D hD finiteGaussianRight σ
  have h := logEnvelope_add isOpen_Ioo (logEnvelope_mul_const isOpen_Ioo hRoot s) hRecord
  simpa only [finiteGaussianFlatLogWeightV4, finiteCascadeTreeReferenceRootFlatRecord,
    zero_add, D, ContinuousLinearMap.comp_apply] using h.bounded

end SKUpper.Marked
