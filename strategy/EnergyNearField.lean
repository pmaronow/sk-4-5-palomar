module
public import EnergyRootConditional
public import EnergyBudget

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def nearAt (η : ℝ) (q u : Level) : Prop := q<u ∧ (u:ℝ)<(q:ℝ)+η

instance nearAt_decidable (η : ℝ) (q u : Level) : Decidable (nearAt η q u) :=
  inferInstanceAs (Decidable (q<u ∧ (u:ℝ)<(q:ℝ)+η))

theorem measurableSet_nearAt (D : Trial) (η : ℝ) :
    MeasurableSet {p : ℝ × Level × Path.Point D | nearAt η (realLevel p.1) p.2.1} := by
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hQ : Measurable (fun p : ℝ × Level × Path.Point D => realLevel p.1) := he.comp measurable_fst
  have hU : Measurable (fun p : ℝ × Level × Path.Point D => p.2.1) := measurable_fst.comp measurable_snd
  exact (measurableSet_lt hQ hU).inter (measurableSet_lt (measurable_subtype_coe.comp hU)
    ((measurable_subtype_coe.comp hQ).add_const η))

def nearDiagonal (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) : ℝ :=
  if nearAt η (realLevel x) u then energyRate D x ω else 0

def nearResidual (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) : ℝ :=
  if nearAt η (realLevel x) u then clockMass D.N D.β D.ρ*‖rootImage D (realLevel x) u ω‖^2 else 0

def nearDisplacement (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) : ℝ :=
  if nearAt η (realLevel x) u then clockMass D.N D.β D.ρ*‖rootDisplacement D (realLevel x) u ω‖^2 else 0

theorem nearDiagonal_meas (D : Trial) (η : ℝ) :
    Measurable (fun p : ℝ × Level × Path.Point D => nearDiagonal D η p.1 p.2.1 p.2.2) := by
  let T : ℝ × Level × Path.Point D → Path.Point D × ℝ := fun p => (p.2.2,p.1)
  have hT : Measurable T := (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hM : Measurable ((fun p : Path.Point D × ℝ => energyRate D p.2 p.1) ∘ T) :=
    (energyRate_meas D).comp hT
  exact Measurable.ite (measurableSet_nearAt D η) hM measurable_const

theorem nearResidual_meas (D : Trial) (η : ℝ) :
    Measurable (fun p : ℝ × Level × Path.Point D => nearResidual D η p.1 p.2.1 p.2.2) := by
  let T : ℝ × Level × Path.Point D → Level × Level × Sample D :=
    fun p => (realLevel p.1,p.2.1,p.2.2)
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hT : Measurable T := (he.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk ((Path.measurable_sample D).comp (measurable_snd.comp measurable_snd)))
  let R := fun p : Level × Level × Sample D => rootImage D p.1 p.2.1 p.2.2
  have hR : Measurable R := measurable_rootImage D
  have hM : Measurable (R ∘ T) := hR.comp hT
  exact Measurable.ite (measurableSet_nearAt D η) ((hM.norm.pow_const 2).const_mul _) measurable_const

theorem nearDisplacement_meas (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (η : ℝ) (u : Level) :
    @Measurable (ℝ × Path.Point D) ℝ ((inferInstance : MeasurableSpace ℝ).prod (Path.past D u)) _
      (fun p => nearDisplacement D η p.1 u p.2) := by
  let _ : MeasurableSpace (Path.Point D) := Path.past D u
  let c : ℝ → Level := fun x => min (realLevel x) u
  have hc : Continuous c := continuous_projIcc.min continuous_const
  let F := fun (x : ℝ) (ω : Path.Point D) => rootDisplacement D (c x) u ω
  have hF₁ (ω : Path.Point D) : Continuous (fun x => F x ω) :=
    ((rootOperator_cont D ω).comp hc).clm_apply
      (continuous_const.sub ((Path.xCont hN hρ ω).comp hc))
  have hF₂ (x : ℝ) : Measurable (F x) := by
    have hc' : c x ≤ u := min_le_right _ _
    have hR : Measurable (fun ω : Path.Point D => rootOperator D (c x) ω) :=
      (rootOperator_past D hN hρ (c x)).mono (Path.pastMono D hc') le_rfl
    have hU : Measurable (Path.x D u) := x_past D hN hρ u
    have hC : Measurable (Path.x D (c x)) := (x_past D hN hρ (c x)).mono (Path.pastMono D hc') le_rfl
    exact measurable_apply_clm hR (hU.sub hC)
  have hM : Measurable (Function.uncurry F) := measurable_uncurry_of_continuous_of_measurable hF₁ hF₂
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hQ : Measurable (fun p : ℝ × Path.Point D => realLevel p.1) := he.comp measurable_fst
  have hK : MeasurableSet {p : ℝ × Path.Point D | nearAt η (realLevel p.1) u} :=
    (measurableSet_lt hQ measurable_const).inter (measurableSet_lt measurable_const
      ((measurable_subtype_coe.comp hQ).add_const η))
  let G := fun p : ℝ × Path.Point D => if nearAt η (realLevel p.1) u then
    clockMass D.N D.β D.ρ*‖F p.1 p.2‖^2 else 0
  have hG : Measurable G := Measurable.ite hK ((hM.norm.pow_const 2).const_mul _) measurable_const
  have hEq : (fun p : ℝ × Path.Point D => nearDisplacement D η p.1 u p.2) = G := by
    funext p
    by_cases hp : nearAt η (realLevel p.1) u
    · simp only [nearDisplacement,G,hp,ite_true,F,c,min_eq_left hp.1.le]
    · simp only [nearDisplacement,G,hp,ite_false]
  rw [hEq]
  exact hG

theorem rootDisplacement_norm_le (D : Trial) (q u : Level) (ω : Path.Point D) :
    ‖rootDisplacement D q u ω‖ ≤ 2 := by
  have h : ‖Path.x D u ω-Path.x D q ω‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (Path.meanNorm D u ω) (Path.meanNorm D q ω)).trans_eq (by norm_num))
  unfold rootDisplacement
  exact ((rootOperator D q ω).le_opNorm _).trans
    ((mul_le_mul (rootOperator_norm D q ω) h (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem nearDisplacement_bounds (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) :
    nearDisplacement D η x u ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ) := by
  unfold nearDisplacement
  have hM := clockMass_nonneg D
  split_ifs
  · refine ⟨mul_nonneg hM (sq_nonneg _),?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rootDisplacement_norm_le D _ _ ω) 2) hM).trans_eq
      (by ring)
  · exact ⟨le_rfl,by positivity⟩

theorem nearResidual_bounds (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) :
    nearResidual D η x u ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ) := by
  unfold nearResidual
  have hM := clockMass_nonneg D
  split_ifs
  · refine ⟨mul_nonneg hM (sq_nonneg _),?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rootImage_norm D _ _ ω) 2) hM).trans_eq
      (by ring)
  · exact ⟨le_rfl,by positivity⟩

theorem nearDiagonal_bounds (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) :
    nearDiagonal D η x u ω ∈ Icc (0:ℝ) (4*clockMass D.N D.β D.ρ) := by
  unfold nearDiagonal
  have hM := clockMass_nonneg D
  split_ifs
  · exact energyRate_bounds D x ω
  · exact ⟨le_rfl,by positivity⟩

theorem nearResidual_le (D : Trial) (η x : ℝ) (u : Level) (ω : Path.Point D) :
    nearResidual D η x u ω ≤ 2*nearDiagonal D η x u ω + 2*nearDisplacement D η x u ω := by
  let q := realLevel x
  have hD : rootImage D q u ω = rootImage D q q ω-rootDisplacement D q u ω := by
    have he : Path.residual D u ω = Path.residual D q ω - (Path.x D u ω-Path.x D q ω) := by
      unfold Path.residual
      abel
    unfold rootImage rootDisplacement
    rw [he,map_sub]
  have hB : ‖rootImage D q u ω‖^2 ≤ 2*‖rootImage D q q ω‖^2+2*‖rootDisplacement D q u ω‖^2 := by
    rw [hD]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by
      nlinarith only [sq_nonneg (‖rootImage D q q ω‖-‖rootDisplacement D q u ω‖)])
  unfold nearResidual nearDiagonal nearDisplacement
  split_ifs
  · have h := mul_le_mul_of_nonneg_left hB (clockMass_nonneg D)
    rw [rootImage_diag] at h
    change clockMass D.N D.β D.ρ*‖rootImage D q u ω‖^2 ≤
      2*(clockMass D.N D.β D.ρ*Path.innovation D q ω)+
      2*(clockMass D.N D.β D.ρ*‖rootDisplacement D q u ω‖^2)
    linarith only [h]
  · norm_num

end
end SKSharp.Energy
