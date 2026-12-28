module
public import EnergyNearField
public import EnergyConditionalIntegral
public import EnergyMinkowski
public import PathLp

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

def nearSlice (D : Trial) (η : ℝ) (a b u : Level) (ω : Path.Point D) : ℝ :=
  ∫ x in Ioc (a:ℝ) (b:ℝ), nearDiagonal D η x u ω+nearResidual D η x u ω

def nearMajorant (D : Trial) (η : ℝ) (a b : Level) (ω : Path.Point D) : ℝ :=
  ∫ u : Level, nearSlice D η a b u ω ∂(D.profile.val : Measure Level)

def nearSupport (η : ℝ) (a b : Level) : Set Level := {u | a<u ∧ (u:ℝ)<(b:ℝ)+η}

theorem measurableSet_nearSupport (η : ℝ) (a b : Level) : MeasurableSet (nearSupport η a b) :=
  (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_subtype_coe measurable_const)

theorem nearSlice_meas (D : Trial) (η : ℝ) (a b : Level) :
    Measurable (fun p : Level × Path.Point D => nearSlice D η a b p.1 p.2) :=
  ((nearDiagonal_meas D η).add (nearResidual_meas D η)).stronglyMeasurable.integral_prod_left'.measurable

theorem nearSlice_bounds (D : Trial) (η : ℝ) (a b u : Level) (ω : Path.Point D) :
    nearSlice D η a b u ω ∈ Icc (0:ℝ) (8*clockMass D.N D.β D.ρ * (volume : Measure ℝ).real (Ioc (a:ℝ) (b:ℝ))) := by
  refine ⟨integral_nonneg fun x => add_nonneg (nearDiagonal_bounds D η x u ω).1 (nearResidual_bounds D η x u ω).1,?_⟩
  apply (le_abs_self _).trans
  let ν := volume.restrict (Ioc (a:ℝ) (b:ℝ))
  have h : ∀ᵐ x ∂ν, ‖nearDiagonal D η x u ω+nearResidual D η x u ω‖ ≤ 8*clockMass D.N D.β D.ρ :=
    .of_forall fun x => by
      rw [Real.norm_of_nonneg (add_nonneg (nearDiagonal_bounds D η x u ω).1 (nearResidual_bounds D η x u ω).1)]
      linarith only [(nearDiagonal_bounds D η x u ω).2,(nearResidual_bounds D η x u ω).2]
  simpa only [nearSlice,Real.norm_eq_abs,ν,Measure.real,Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const h

theorem nearSlice_zero_of_not_mem (D : Trial) (η : ℝ) (a b u : Level) (ω : Path.Point D)
    (hu : u ∉ nearSupport η a b) : nearSlice D η a b u ω = 0 := by
  unfold nearSlice
  rw [show (0:ℝ) = ∫ x in Ioc (a:ℝ) (b:ℝ), (0:ℝ) by simp]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have he : (realLevel x : ℝ) = x := by
    change (projIcc 0 1 zero_le_one x : ℝ) = x
    rw [projIcc_of_mem _ ⟨a.2.1.trans hx.1.le,hx.2.trans b.2.2⟩]
  have hne : ¬ nearAt η (realLevel x) u := by
    intro h
    apply hu
    refine ⟨?_,?_⟩
    · have hlt : (realLevel x : ℝ) < u := h.1
      exact hx.1.trans (he ▸ hlt)
    · have hl : (realLevel x:ℝ)+η ≤ (b:ℝ)+η := by rw [he]; gcongr; exact hx.2
      exact h.2.trans_le hl
  simp [nearDiagonal,nearResidual,hne]

theorem nearSlice_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (η : ℝ)
    (a b u : Level) (hab : a ≤ b) (k : ℕ) (hk : 0 < k) :
    MomentBound (Path.law D) k (nearSlice D η a b u)
      (5*lpNorm (energyIntegral D a b) (k:ENNReal) (Path.law D)) := by
  let Q := Path.law D
  let ν := volume.restrict (Ioc (a:ℝ) (b:ℝ))
  let J := energyIntegral D a b
  let F := fun p : ℝ × Path.Point D => nearDisplacement D η p.1 u p.2
  let G := fun p : ℝ × Path.Point D => nearDiagonal D η p.1 u p.2
  let V := fun p : ℝ × Path.Point D => nearResidual D η p.1 u p.2
  let A := fun ω : Path.Point D => ∫ x,G (x,ω) ∂ν
  let R := fun ω : Path.Point D => ∫ x,F (x,ω) ∂ν
  let S := nearSlice D η a b u
  let C := lpNorm J (k:ENNReal) Q
  let B := 4*clockMass D.N D.β D.ρ
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (clockMass_nonneg D)
  have hMp := Path.pastLe hN hρ u
  have hFm : @Measurable (ℝ × Path.Point D) ℝ ((inferInstance : MeasurableSpace ℝ).prod (Path.past D u)) _ F :=
    nearDisplacement_meas D hN hρ η u
  have hF : Measurable F := hFm.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hMp)) le_rfl
  let T : ℝ × Path.Point D → ℝ × Level × Path.Point D := fun p => (p.1,u,p.2)
  have hT : Measurable T := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hG : Measurable G := (nearDiagonal_meas D η).comp hT
  have hV : Measurable V := (nearResidual_meas D η).comp hT
  have hCE (x : ℝ) : (fun ω => F (x,ω)) ≤ᵐ[Q] Q[(fun ω => G (x,ω))|Path.past D u] := by
    let q := realLevel x
    by_cases hx : nearAt η (realLevel x) u
    · have hn := rootDisplacement_condLe D hN hρ q u hx.1.le
      simp only [F,G,nearDisplacement,nearDiagonal,hx,ite_true,energyRate]
      have he := condExp_smul (μ:=Q) (clockMass D.N D.β D.ρ) (Path.innovation D q) (Path.past D u)
      filter_upwards [hn,he] with ω hω heω
      change _ ≤ (Q[(clockMass D.N D.β D.ρ) • Path.innovation D q|Path.past D u]) ω
      rw [heω]
      exact mul_le_mul_of_nonneg_left hω (clockMass_nonneg D)
    · simp only [F,G,nearDisplacement,nearDiagonal,hx,ite_false]
      rw [show (fun _ : Path.Point D => (0:ℝ)) = 0 by rfl,condExp_zero]
  have hfB (p : ℝ × Path.Point D) : ‖F p‖ ≤ B := by
    have h := nearDisplacement_bounds D η p.1 u p.2
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hgB (p : ℝ × Path.Point D) : ‖G p‖ ≤ B := by
    have h := nearDiagonal_bounds D η p.1 u p.2
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hCA : R ≤ᵐ[Q] Q[A|Path.past D u] :=
    integral_le_condExp_of_pointwise hMp F G hFm hG B hfB hgB (.of_forall hCE)
  have hAn (ω : Path.Point D) : 0 ≤ A ω := integral_nonneg fun x => (nearDiagonal_bounds D η x u ω).1
  have hAJ (ω : Path.Point D) : A ω ≤ J ω := by
    have hi₁ : Integrable (fun x => G (x,ω)) ν := Integrable.of_bound
      (hG.comp measurable_prodMk_right).aestronglyMeasurable B (.of_forall fun x => hgB (x,ω))
    have hi₂ := ((energyRate_cont D ω).intervalIntegrable (μ:=volume) (a:ℝ) (b:ℝ)).1
    change A ω ≤ ∫ x in (a:ℝ)..(b:ℝ),energyRate D x ω
    rw [intervalIntegral.integral_of_le hab]
    exact integral_mono hi₁ hi₂ fun x => by
      change nearDiagonal D η x u ω ≤ energyRate D x ω
      unfold nearDiagonal
      split_ifs
      · exact le_rfl
      · exact (energyRate_bounds D x ω).1
  have hAB : MomentBound Q k A C := by
    have hJ := (MomentBound.iff_norm hk (energyIntegral_bounded D (show (a:ℝ) ≤ b from hab)) (lpNorm_nonneg (f:=J))).mpr le_rfl
    refine hJ.mono hG.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable (.of_forall fun ω => ?_)
    change |A ω| ≤ |J ω|
    rw [abs_of_nonneg (hAn ω),abs_of_nonneg (energyIntegral_bounds D (show (a:ℝ) ≤ b from hab) ω).1]
    exact hAJ ω
  have hPoint (ω : Path.Point D) : S ω ≤ 3*A ω+2*R ω := by
    have hi₁ : Integrable (fun x => G (x,ω)) ν := Integrable.of_bound
      (hG.comp measurable_prodMk_right).aestronglyMeasurable B (.of_forall fun x => hgB (x,ω))
    have hi₂ : Integrable (fun x => F (x,ω)) ν := Integrable.of_bound
      (hF.comp measurable_prodMk_right).aestronglyMeasurable B (.of_forall fun x => hfB (x,ω))
    have hi₃ : Integrable (fun x => V (x,ω)) ν := Integrable.of_bound
      (hV.comp measurable_prodMk_right).aestronglyMeasurable B (.of_forall fun x => by
        have h := nearResidual_bounds D η x u ω
        exact (Real.norm_of_nonneg h.1).trans_le h.2)
    change (∫ x,G (x,ω)+V (x,ω) ∂ν) ≤ _
    unfold A R
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hi₁.const_mul _) (hi₂.const_mul _)]
    apply integral_mono (hi₁.add hi₃) ((hi₁.const_mul _).add (hi₂.const_mul _))
    intro x
    have h := nearResidual_le D η x u ω
    change nearDiagonal D η x u ω+nearResidual D η x u ω ≤
      3*nearDiagonal D η x u ω+2*nearDisplacement D η x u ω
    linarith only [h]
  have hNorm := (hAB.scale 3).add ((hAB.cond hk (m:=Path.past D u)).scale 2) hk
  have hS : Measurable S := (nearSlice_meas D η a b).comp (measurable_const.prodMk measurable_id)
  have hdom : ∀ᵐ ω ∂Q, |S ω| ≤ |((fun ω => 3*A ω)+(fun ω => 2*Q[A|Path.past D u] ω)) ω| := by
    filter_upwards [hCA] with ω hw
    rw [abs_of_nonneg (nearSlice_bounds D η a b u ω).1]
    change S ω ≤ |3*A ω+2*Q[A|Path.past D u] ω|
    exact (hPoint ω).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤2))).trans (le_abs_self _))
  refine (hNorm.mono hS.aestronglyMeasurable hdom).enlarge ?_
  simp only [abs_of_nonneg (show (0:ℝ)≤3 by norm_num),abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  unfold C J Q
  exact le_of_eq (by ring)

theorem nearMajorant_moment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (η : ℝ)
    (a b : Level) (hab : a ≤ b) (k : ℕ) (hk : 2 ≤ k) {m : ℝ}
    (hm : ((D.profile.val : Measure Level).real (nearSupport η a b)) ≤ m) :
    lpNorm (nearMajorant D η a b) (k:ENNReal) (Path.law D) ≤
      5*m*lpNorm (energyIntegral D a b) (k:ENNReal) (Path.law D) := by
  let μ := (D.profile.val : Measure Level)
  let ν := μ.restrict (nearSupport η a b)
  let F := fun p : Path.Point D × Level => nearSlice D η a b p.2 p.1
  let C := 5*lpNorm (energyIntegral D a b) (k:ENNReal) (Path.law D)
  let B := 8*clockMass D.N D.β D.ρ * (volume : Measure ℝ).real (Ioc (a:ℝ) (b:ℝ))
  have hF : Measurable F := (nearSlice_meas D η a b).comp measurable_swap
  have hC : 0 ≤ C := mul_nonneg (by norm_num) lpNorm_nonneg
  have h := integral_lpNorm_le_envelope (P:=Path.law D) (ν:=ν) F hF B
    (fun p => nearSlice_bounds D η a b p.2 p.1) k (by omega) (fun _ => C)
    (integrable_const _) (.of_forall fun _ => hC) (.of_forall fun u => by
      have hS := (nearSlice_moment D hN hρ η a b u hab k (by omega)).bound
      have he (ω : Path.Point D) : |nearSlice D η a b u ω| = nearSlice D η a b u ω :=
        abs_of_nonneg (nearSlice_bounds D η a b u ω).1
      simp_rw [he] at hS
      exact hS)
  have he : nearMajorant D η a b = fun ω => ∫ u,F (ω,u) ∂ν := by
    funext ω
    change (∫ u,nearSlice D η a b u ω ∂μ) = ∫ u in nearSupport η a b,nearSlice D η a b u ω ∂μ
    rw [← integral_indicator (measurableSet_nearSupport η a b)]
    apply integral_congr_ae
    exact .of_forall fun u => by
      by_cases hu : u ∈ nearSupport η a b
      · simp [hu]
      · simp [hu,nearSlice_zero_of_not_mem D η a b u ω hu]
  rw [he]
  refine h.trans ?_
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
  exact (mul_le_mul_of_nonneg_right hm hC).trans_eq (by unfold C; ring)

end
end SKSharp.Energy
