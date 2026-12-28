module
public import EnergyMatrixRoot

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def rootOperator (D : Trial) (q : Level) (ω : Sample D) : Field D.N →L[ℝ] Field D.N :=
  (Matrix.toEuclideanCLM (n:=Fin D.N) (𝕜:=ℝ)) (hessianRoot D q ω)

def rootColumn (D : Trial) (q : Level) (j : Fin D.N) (ω : Sample D) : Field D.N :=
  rootOperator D q ω (EuclideanSpace.single j 1)

def rootImage (D : Trial) (q u : Level) (ω : Sample D) : Field D.N :=
  rootOperator D q ω (Path.residual D u ω)

theorem rootOperator_norm (D : Trial) (q : Level) (ω : Sample D) : ‖rootOperator D q ω‖ ≤ 1 :=
  (Matrix.l2_opNorm_toEuclideanCLM _).trans_le (hessianRoot_norm D q ω)

theorem rootColumn_norm (D : Trial) (q : Level) (j : Fin D.N) (ω : Sample D) : ‖rootColumn D q j ω‖ ≤ 1 := by
  unfold rootColumn
  exact ((rootOperator D q ω).le_opNorm _).trans (by simpa using rootOperator_norm D q ω)

theorem rootImage_norm (D : Trial) (q u : Level) (ω : Sample D) : ‖rootImage D q u ω‖ ≤ 2 := by
  unfold rootImage
  exact ((rootOperator D q ω).le_opNorm _).trans
    ((mul_le_mul (rootOperator_norm D q ω) (Path.residualNorm D u ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem rootOperator_selfAdjoint (D : Trial) (q : Level) (ω : Sample D) :
    star (rootOperator D q ω) = rootOperator D q ω := by
  unfold rootOperator
  rw [← map_star,Matrix.star_eq_conjTranspose,(hessianRoot_hermitian D q ω).eq]

theorem rootOperator_square (D : Trial) (q : Level) (ω : Sample D) :
    rootOperator D q ω * rootOperator D q ω = normalizedHessian D q ω := by
  unfold rootOperator
  rw [← map_mul,hessianRoot_square,hessianMatrix_toEuclideanCLM]

theorem rootOperator_inner (D : Trial) (q : Level) (ω : Sample D) (u v : Field D.N) :
    ⟪rootOperator D q ω u,rootOperator D q ω v⟫_ℝ = ⟪u,normalizedHessian D q ω v⟫_ℝ := by
  let A := rootOperator D q ω
  have hA : A.adjoint = A := rootOperator_selfAdjoint D q ω
  rw [← A.adjoint_inner_right]
  change ⟪u,A.adjoint (A v)⟫_ℝ = _
  rw [hA]
  change ⟪u,(A*A) v⟫_ℝ = _
  exact congrArg (fun T : Field D.N →L[ℝ] Field D.N => ⟪u,T v⟫_ℝ) (rootOperator_square D q ω)

theorem markedCross_root (D : Trial) (q u : Level) (ω : Sample D) :
    markedCross D q u ω = ⟪rootImage D q q ω,rootImage D q u ω⟫_ℝ :=
  (rootOperator_inner D q ω _ _).symm

theorem rootImage_diag (D : Trial) (q : Level) (ω : Sample D) : ‖rootImage D q q ω‖^2 = Path.innovation D q ω := by
  rw [← markedCross_diag,markedCross_root,real_inner_self_eq_norm_sq]

theorem rootColumn_projection (D : Trial) (q : Level) (j : Fin D.N) (ω : Sample D) (v : Field D.N) :
    ⟪rootColumn D q j ω,v⟫_ℝ = rootOperator D q ω v j := by
  let A := rootOperator D q ω
  have hA : A.adjoint = A := rootOperator_selfAdjoint D q ω
  change ⟪A (EuclideanSpace.single j 1),v⟫_ℝ = A v j
  rw [← A.adjoint_inner_right,hA]
  simp only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_one,one_mul]

theorem rootColumn_trace (D : Trial) (q : Level) (ω : Sample D) :
    (∑ j : Fin D.N, ‖rootColumn D q j ω‖^2) = (hessianMatrix D q ω).trace := by
  simp only [rootColumn,← real_inner_self_eq_norm_sq,rootOperator_inner,EuclideanSpace.inner_single_left,
    starRingEnd_apply,star_one,one_mul,Matrix.trace,Matrix.diag,hessianMatrix_entries]

theorem measurable_rootImage (D : Trial) :
    Measurable (fun p : Level × Level × Sample D => rootImage D p.1 p.2.1 p.2.2) := by
  let Ω := Level × Level × Sample D
  let T : Ω → Level × Sample D := fun p => (p.1,p.2.2)
  let U : Ω → Level × Sample D := fun p => p.2
  have hT : Measurable T := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hU : Measurable U := measurable_snd
  have hH : Measurable ((Function.uncurry (hessianRoot D)) ∘ T) := (measurable_hessianRoot D).comp hT
  let R := fun p : Level × Sample D => Path.residual D p.1 p.2
  have hRm : Measurable R := measurable_markedResidual D
  have hR : Measurable (R ∘ U) := hRm.comp hU
  let F := fun p : RealMatrix D.N × Field D.N => (Matrix.toEuclideanCLM (n:=Fin D.N) (𝕜:=ℝ)) p.1 p.2
  have hF : Measurable F := (Matrix.continuous_uncurry_toEuclideanCLM (n:=Fin D.N) (𝕜:=ℝ)).measurable
  let Z : Ω → RealMatrix D.N × Field D.N := fun p => (hessianRoot D p.1 p.2.2, R (U p))
  have hZ : Measurable Z := hH.prodMk hR
  have h : Measurable (F ∘ Z) := hF.comp hZ
  exact h

theorem measurable_rootImage_at (D : Trial) (q u : Level) :
    Measurable (fun ω : Path.Point D => rootImage D q u ω) := by
  let T : Path.Point D → Level × Level × Sample D := fun ω => (q,u,ω)
  have hSample : Measurable (fun ω : Path.Point D => (show Sample D from ω)) := Path.measurable_sample D
  have hT : Measurable T := measurable_const.prodMk (measurable_const.prodMk hSample)
  let F := fun p : Level × Level × Sample D => rootImage D p.1 p.2.1 p.2.2
  have hF : Measurable F := measurable_rootImage D
  have h : Measurable (F ∘ T) := hF.comp hT
  exact h

theorem rawPast_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) : brownianPast D q ≤ Path.past D q := by
  have hraw := (native.spin.1 D hN hρ).1
  have hmono : Monotone (brownianPast D) := fun _ _ h =>
    MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono h))
  unfold Path.past augmentedPast
  split_ifs
  · exact le_sup_of_le_left ((hraw q).ge)
  · exact le_iInf fun r => le_sup_of_le_left ((hmono r.2.le).trans ((hraw r.val).ge))

theorem rootColumn_past (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (j : Fin D.N) :
    Measurable[Path.past D q] (fun ω : Path.Point D => rootColumn D q j ω) := by
  let σ : Configuration D.N := default
  have hRoot : Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal]
      (fun ω => hessianRoot D q (ω,σ)) := hessianRoot_prefix D q σ
  have hH : Measurable[brownianPast D q] (fun z : Sample D => hessianRoot D q z) :=
    hRoot.comp (comap_measurable Prod.fst)
  let F := fun p : RealMatrix D.N × Field D.N => (Matrix.toEuclideanCLM (n:=Fin D.N) (𝕜:=ℝ)) p.1 p.2
  have hF : Measurable F := (Matrix.continuous_uncurry_toEuclideanCLM (n:=Fin D.N) (𝕜:=ℝ)).measurable
  let Z := fun z : Sample D => (hessianRoot D q z, (EuclideanSpace.single j 1 : Field D.N))
  have hZ : Measurable[brownianPast D q] Z := hH.prodMk measurable_const
  have hV : Measurable[brownianPast D q] (F ∘ Z) := hF.comp hZ
  exact hV.mono (rawPast_le D hN hρ q) le_rfl

end
end SKSharp.Energy
