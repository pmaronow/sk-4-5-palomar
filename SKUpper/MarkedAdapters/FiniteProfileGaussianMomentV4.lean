module
public import SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
public import SKUpper.MarkedAdapters.FiniteProfileRootGaussianV3
public import FourPapersCommon.FiniteCascadeGaussianSpinIntegral
import all SKUpper.MarkedAdapters.NativeTerminalForkV3
import all SKUpper.MarkedAdapters.FiniteProfileRootGaussianV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy FiniteCascadeGenealogy QuantitativePaper

open private fixedRowEdge_eq fixedRowEdge_markov from SKUpper.MarkedAdapters.NativeTerminalForkV3
open private rowEnergy_oldDisorder_eq_add from SKUpper.MarkedAdapters.FiniteProfileRootGaussianV3

def finiteGaussianSpinNumeratorV4 {S I J : Type}
    [Fintype S] [Fintype I] [Fintype J] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (P : Samples S T.asGenealogy → ℝ) :=
  ∫ z, Real.exp (s * finiteStateGaussianTerminalCascade V a L d (B z)) *
    (∫ σ, P σ ∂finiteCascadeGenealogyKernel V a L T.asGenealogy (B z))
    ∂stdGaussian (FiniteStateGaussianInput J)

def genealogySpinAddress : {d : ℕ} → (T : FiniteTerminalGenealogy d) →
    SpinAddress T → T.asGenealogy.Leaf
  | _, .leaf => id
  | _, .advance T => genealogySpinAddress T
  | _, .fork T U => Sum.map (genealogySpinAddress T) (genealogySpinAddress U)

def finiteProfileLabeledTestV4 (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (σ : Samples (SourceSpin D) G.tree.asGenealogy) : ℝ :=
  P (fun i => eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)) σ)

private theorem observationLeafSpin_eq_eval {E S : Type} {d : ℕ} (T : FiniteTerminalGenealogy d)
    (i : SpinAddress T) (z : Records E S T) :
    spinAt (E := E) (S := S) i z = eval T.asGenealogy (genealogySpinAddress T i) (spins T z) := by
  induction T with
  | leaf => rfl
  | advance T ih => exact ih i z.2
  | fork T U ihT ihU =>
    cases i with
    | inl i => exact ihT i z.1
    | inr i => exact ihU i z.2

theorem rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 (D : Trial) {k : ℕ}
    (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (G : OriginalTree k) (P : SourceTest D k)
    (hMass : ∀ j < G.depth, (R.μ : Measure Level) (Set.Ioo (G.level (j+1)) (G.level j)) = 0) :
    rootNormalizer R * rowTestValue D R G P =
      finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0)
        (fun j => Paper.parisiCDF R.μ (G.level (j+1)))
        (fun j => rowGaussianInput R (G.level (j+1)) (G.level j)) R.s G.tree (rowBondGaussianInput R)
        (finiteProfileLabeledTestV4 D G P) := by
  let m := (D.N-1)+2
  let q := G.level
  let E := fun j => rowFixedEdgeKernelV3 R (q (j+1)) (q j)
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let Q := finiteProfileLabeledTestV4 D G P
  let X := fun w : Records (VectorBrownianSample m) (Configuration m) G.tree => Q (spins G.tree w)
  let K := rowRootRecordKernel R q E G.tree
  have hE (j : ℕ) : IsMarkovKernel (E j) := fixedRowEdge_markov R hR _ _ (G.schedule.1 (Nat.le_succ j))
  have hEp (j : ℕ) (z : RowEntrance m) : E j z = freshEdge R z.1 (q (j+1)) (q j) z.2 :=
    fixedRowEdge_eq R hR _ _ z
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  have hX : Measurable X := (show Measurable P from Measurable.of_discrete).comp
    (Measurable.of_eval fun i => (measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i))).comp (measurable_spins G.tree))
  have hQ : Measurable Q :=
    (show Measurable P from Measurable.of_discrete).comp (Measurable.of_eval fun i =>
      measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels i)))
  let := (normalizedRowLawsV3.1 m R hR).1
  let := rowRecordKernel_markov R q E hE G.tree
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  obtain ⟨C,hC⟩ := (Set.finite_range fun z => ‖P z‖).bddAbove
  have hi : Integrable (fun z => X z.2) (rowRoot R ⊗ₘ K) :=
    (integrable_const C).mono' (hX.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun z => hC ⟨_,rfl⟩)
  have hRaw : rowTestValue D R G P = ∫ g, (∫ w, X w ∂K g) ∂rowRoot R := by
    unfold rowTestValue
    simp_rw [observationLeafSpin_eq_eval G.tree]
    rw [rawLaw_eq_compProd R q E hE hEp]
    change (∫ w, X w.2 ∂rowRoot R ⊗ₘ K) = _
    exact Measure.integral_compProd hi
  let A := rowBondGaussianInput R
  let V := rowEnergy R 0 0
  let F := finiteStateGaussianTerminalCascade V a L G.depth
  let P₀ := fun g : Couplings m => ∫ w, X w ∂K g
  let U := fun g : Couplings m => Real.exp (R.s * rowPotential R g 0 0)
  have hP₀ : Measurable P₀ := hX.stronglyMeasurable.integral_kernel.measurable
  have hClock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hU : Measurable U :=
    (((measurable_rowPotential R hClock).comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))).const_mul _).exp
  have hPos := (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.1
  have hTilt : Measurable (fun g : Couplings m => ENNReal.ofReal (U g / rootNormalizer R)) :=
    (hU.div_const _).ennreal_ofReal
  have hCouplingLaw : couplingLaw m = (stdGaussian (FiniteStateGaussianInput (Edge m))).map WithLp.ofLp :=
    (stdGaussian_map_ofLp (I := Edge m)).symm
  rw [hRaw]
  change rootNormalizer R * ∫ g, P₀ g ∂(couplingLaw m).withDensity (fun g =>
      ENNReal.ofReal (U g / rootNormalizer R)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hTilt (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  have hCancel (g : Couplings m) : rootNormalizer R *
      ((ENNReal.ofReal (U g / rootNormalizer R)).toReal • P₀ g) = U g * P₀ g := by
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hPos.le), smul_eq_mul,
      ← mul_assoc, mul_div_cancel₀]
    exact hPos.ne'
  simp_rw [hCancel]
  have hUP : Measurable (fun g => U g * P₀ g) := hU.mul hP₀
  rw [hCouplingLaw, integral_map (WithLp.measurable_ofLp 2 _).aemeasurable hUP.aestronglyMeasurable]
  unfold finiteGaussianSpinNumeratorV4
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  let g : Couplings m := WithLp.ofLp z
  have hShift : rowEnergy R g 0 = fun σ => V σ + A z σ :=
    funext fun σ => by simpa only [g, WithLp.toLp_ofLp] using rowEnergy_oldDisorder_eq_add R g σ
  have hZero : finiteProfileField (0 : Fin m → ℝ) = 0 := by simp [finiteProfileField]
  have hUeq : rowPotential R g 0 0 = F (A z) := by
    rw [← G.schedule.2.2, rowPotential_finiteGaussian_of_openMassZeroV3 R hR g q G.schedule.2.1
      G.schedule.1 G.depth hMass, hShift, finiteStateGaussianTerminalCascade_terminal_add]
    change F (finiteProfileField 0 + A z) = _
    rw [hZero,zero_add]
  have hP₀eq : P₀ g = ∫ σ, Q σ ∂finiteCascadeGenealogyKernel V a L G.tree.asGenealogy (A z) := by
    change (∫ w, Q (spins G.tree w) ∂K g) = _
    rw [← integral_map (measurable_spins G.tree).aemeasurable hQ.aestronglyMeasurable]
    unfold K rowRootRecordKernel
    rw [Kernel.comap_apply, ← Kernel.map_apply _ (measurable_spins G.tree)]
    change (∫ σ, Q σ ∂rowSpinKernel R q E G.tree (g,0)) = _
    rw [rowSpinKernel_finiteProfileV3 R hR q G.schedule.2.1 G.schedule.1 G.tree hMass,
      hShift, finiteCascadeGenealogyKernel_terminal_add V (A z) a ha L G.tree.asGenealogy,
      Kernel.comap_apply, hZero, zero_add]
  change U g * P₀ g = _
  simp only [U,hUeq,hP₀eq,F,V,a,L,A,Q,q]

end SKUpper.Marked
