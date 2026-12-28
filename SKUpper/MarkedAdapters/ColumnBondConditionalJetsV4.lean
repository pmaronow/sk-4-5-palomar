module
public import SKUpper.MarkedAdapters.IncidentBondPotentialV4
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
public import SKUpper.Definitions.Local.III.Column
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter QuantitativePaper
open scoped Topology BigOperators Classical
set_option maxHeartbeats 900000
namespace SKUpper.Marked
open IncidentAnalysis
open private bondLineSharpV4 from SKUpper.MarkedAdapters.IncidentShiftAnalysis

theorem bondShift_meanV4 (D : Trial) {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hr : AdmissibleRow R) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) (u : ℝ) :
    HasDerivAt (fun t => rowPotential (rowBondPerturbation R e t) g a x)
      (sourceConditionalMean (rowBondPerturbation R e u) g a x
        (bondEdgeFeatureV4 e)) u := by
  apply IncidentAnalysis.bondMeanOfPrefixV4 D e R (fun j => (hr.2.2.2 j).2.1) hμ hs
  · exact fun t b h => edgeProb (rowBondPerturbation R _ t) hr g a b x h.le
  · exact fun b q l h => nativeEdge_prefix (rowBondPerturbation R _ u) hr g a q b x l.le h.le

theorem bondShift_hessianV4 (D : Trial) {m : ℕ} (e : Edge m)
    (R : CascadeRow m) (hr : AdmissibleRow R) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    (g : Couplings m) (a : Level) (ha : a < 1) (x : Fin m → ℝ) (u : ℝ) :
    HasDerivAt (deriv (fun t => rowPotential (rowBondPerturbation R e t) g a x))
      (1 - cdf D a * (sourceConditionalMean (rowBondPerturbation R e u) g a x
        (bondEdgeFeatureV4 e))^2 - ∫ r in Ioi a,
        sourceFutureSquare (rowBondPerturbation R e u) g a r x
          (bondEdgeFeatureV4 e) ∂freeMeasure D) u := by
  let S := rowBondPerturbation R e u
  let M := fun r y => sourceConditionalMean S g r y (bondEdgeFeatureV4 e)
  let grad := fun (r : Level) (y : Fin m → ℝ) => deriv
    (fun t => rowPotential (rowBondPerturbation R e t) g r y) u
  have mono j := (hr.2.2.2 j).2.1
  have hg r y : grad r y = M r y := (bondShift_meanV4 D e R hr hμ hs g r y u).deriv
  apply IncidentAnalysis.bondHessianOfTowerV4 D e R mono hμ hs g a ha x u
  · exact fun t q y => (bondShift_meanV4 D e R hr hμ hs g q y t).deriv
  · exact edgeProb S hr g a 1 x ha.le
  intro q hq φ hφ bound
  have hm : Measurable (M 1) := by
    rw [show M 1 = grad 1 from funext fun y => (hg 1 y).symm]
    exact (IncidentAnalysis.measurableBondGradientV4 e R mono g u).comp
      (f := fun y => ((1 : Level),y)) (measurable_const.prodMk measurable_id)
  have hb y : |M 1 y| ≤ 1 := by
    rw [← hg]
    exact (IncidentAnalysis.bondLineBoundsV4 e R mono g 1 y u).2.1
  have h := nativeEdge_tower S hr g a q 1 x hq.1.le hq.2.le φ (M 1) hφ hm bound hb
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => congrArg (_ * ·) ?_))
  exact (IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral S mono g q
    (edgeField R a x w q) (bondEdgeFeatureV4 e)).symm

def columnIncidentEdgeV4 (D : Trial) (i : Fin D.N) : Edge (D.N+1) :=
  ⟨(i.castSucc, ⟨D.N,Nat.lt_succ_self _⟩),i.isLt⟩

theorem columnDirection_eq_bondShiftV4 (D : Trial) (i : Fin D.N) (t : ℝ) :
    columnRow D (columnDirection i t) = rowBondPerturbation (columnRow D 0) (columnIncidentEdgeV4 D i) t := by
  let e₀ := columnIncidentEdgeV4 D i
  have hb (e : Edge (D.N + 1)) :
      (columnRow D (columnDirection i t)).bondShift e = if e = e₀ then t else 0 := by
    by_cases he : e = e₀
    · subst e
      simp [columnRow, columnDirection, e₀, columnIncidentEdgeV4]
    · rw [ite_eq_right he]
      unfold columnRow
      dsimp only
      split
      · rename_i h
        apply ite_eq_right
        intro hi
        apply he
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun j : Fin D.N => j.val) hi
        · exact Fin.ext h.2
      · rfl
  have hz (e : Edge (D.N + 1)) : (columnRow D 0).bondShift e = 0 := by
    unfold columnRow
    dsimp only
    split <;> rfl

  have he : (columnRow D (columnDirection i t)).bondShift =
      (rowBondPerturbation (columnRow D 0) e₀ t).bondShift := by
    funext e
    rw [hb]
    simp only [rowBondPerturbation,hz,zero_add]
  exact congrArg (fun shift => {columnRow D (columnDirection i t) with bondShift := shift}) he

theorem columnFeatureProfile_conditionalJetsV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (i : Fin D.N) (g : Couplings (D.N+1)) (a : Level)
    (x : Fin (D.N+1) → ℝ) (u : ℝ) :
    let R := columnRow D (columnDirection i u)
    let F := fun σ => columnProbeSpin D σ * Paper.spinSign (columnOldSpins D σ i)
    let m := sourceConditionalMean R g a x F
    HasDerivAt (columnFeatureProfile D i g a x) m u ∧
      HasDerivAt (deriv (columnFeatureProfile D i g a x))
        (1 - cdf D a*m^2 - ∫ r in Ioi a, sourceFutureSquare R g a r x F ∂freeMeasure D) u := by
  intro R F m
  let e := columnIncidentEdgeV4 D i
  let S := columnRow D 0
  have hS : AdmissibleRow S := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).2 0
  have hU : columnFeatureProfile D i g a x = fun t => rowPotential (rowBondPerturbation S e t) g a x := by
    funext t
    unfold columnFeatureProfile
    rw [columnDirection_eq_bondShiftV4]
  have he : R = rowBondPerturbation S e u := columnDirection_eq_bondShiftV4 D i u
  have hM := bondShift_meanV4 D e S hS rfl rfl g a x u
  have hm : sourceConditionalMean (rowBondPerturbation S e u) g a x (bondEdgeFeatureV4 e) = m := by
    rw [← he]
    rfl
  rw [hU]
  refine ⟨hm ▸ hM,?_⟩
  rcases a.property.2.lt_or_eq with ha | ha
  · have h₂ := bondShift_hessianV4 D e S hS rfl rfl g a ha x u
    rw [hm,← he] at h₂
    exact h₂
  · have ha' : a = 1 := Subtype.ext ha
    subst a
    have htop : Paper.parisiCDF S.μ ((1 : Level) : ℝ) = 1 := Paper.parisiCDF_eq_one_of_one_le _ le_rfl
    obtain ⟨hU',_,lo,hi⟩ := bondLineSharpV4 e S (fun j => (hS.2.2.2 j).2.1) g 1 x u
    rw [htop,one_mul] at lo
    have empty : Ioi (1 : Level) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r h => not_lt_of_ge r.property.2 h
    rw [empty,setIntegral_empty,sub_zero,show cdf D ((1 : Level) : ℝ) = 1 from htop,one_mul]
    have d := (hU'.differentiable_deriv_two u).hasDerivAt
    rw [le_antisymm hi lo,hM.deriv,hm] at d
    exact d

end SKUpper.Marked
