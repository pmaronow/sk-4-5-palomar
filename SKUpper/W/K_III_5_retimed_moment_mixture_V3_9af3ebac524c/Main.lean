module
public import SKUpper.Marked.DyadicRowLimit
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.ColumnMovingHeatV3
public import SKUpper.Assemblies.III.ColumnHeatRecordV3
public import SKUpper.Marked.ActualRow
public import SKUpper.MarkedAdapters.RowLawsV3
public import QuantitativeFollowup.FollowupCavityMixtureCovariance
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal

namespace SKUpper.ColumnHeat

private theorem sourceDomain_pos {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hd : sourceTestDomain D K tag) : 0 < D.ρ := by
  have h := hd.2.2.2.2
  cases tag with
  | ordinary => exact h.2.1
  | hard => exact (h.1.2.1.trans h.1.2.2.1).trans_le h.2.1.1
  | middle => exact ((h.1.2.1.trans h.1.2.2.1).trans h.1.2.2.2.1).trans_le h.2.1.1

private theorem heatClock_admissible (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) (rows : Marked.TrialRowsAdmissibleStatement)
    (ζ : Level) (θ : Fin D.N → ℝ) :
    AdmissibleRow (heatedColumnWithShifts D ζ θ) := by
  let hC : Marked.ClockData D :=
    Marked.trialClockData_of_frozen Marked.trialVarianceTransportV4 D K tag hd.2.2
  have hbase := (rows D K tag hd.2.1 hd.2.2).2 0
  have hα : 0 ≤ incidentVariance D := Marked.incidentVariance_nonneg D
  have hc : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hdv : 0 ≤ scalarSpeed D := add_nonneg hc hα
  let V : Level → ℝ := fun q => (varianceMap D q : ℝ)
  have hVmono : Monotone V := fun a b hab => hC.2.1 hab
  obtain ⟨L, hVL⟩ := hC.2.2.1
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have hVlip : LipschitzWith (1 * L) V := hlin.comp hVL
  have hVzero : V 0 = 0 := by simpa [V] using congrArg (fun x : Level => (x : ℝ)) hC.1
  have hVnonneg (q : Level) : 0 ≤ V q := (varianceMap D q).property.1
  have hformula (q : Level) : scalarSpeed D * V q =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q := by
    simpa [V] using hC.2.2.2 q
  have hclock (q : Level) : (columnHeatRow D ζ).clock (Fin.last D.N) q =
      (ζ : ℝ) * fieldSpeed D.β D.ρ * (q : ℝ) +
        (1 - (ζ : ℝ)) * scalarSpeed D * V q := by
    have hlast : ¬ (Fin.last D.N).val < D.N := by simp
    rw [show (columnHeatRow D ζ).clock (Fin.last D.N) q =
      scalarSpeed D * (varianceMap D q : ℝ) - (ζ : ℝ) * incidentVariance D * extendedMean D q by
        simp [columnHeatRow, columnRow, hlast]]
    have hvar : scalarSpeed D * (varianceMap D q : ℝ) =
        fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q :=
      hC.2.2.2 q
    rw [hvar]
    rw [show (1 - (ζ : ℝ)) * scalarSpeed D * V q =
      (1 - (ζ : ℝ)) * (scalarSpeed D * V q) by ring]
    rw [← hformula q]
    have hmeanVar : incidentVariance D * extendedMean D q =
        scalarSpeed D * V q - fieldSpeed D.β D.ρ * (q : ℝ) := by
      linarith [hformula q]
    rw [show (ζ : ℝ) * incidentVariance D * extendedMean D q =
      (ζ : ℝ) * (incidentVariance D * extendedMean D q) by ring]
    rw [hmeanVar]
    ring
  refine ⟨hbase.1, hbase.2.1, ?_, ?_⟩
  · intro e
    simpa [heatedColumnWithShifts, columnRow] using hbase.2.2.1 e
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · by_cases hi : i.val = D.N
      · have hei : i = Fin.last D.N := Fin.ext hi
        subst i
        change (columnHeatRow D ζ).clock (Fin.last D.N) 0 = 0
        rw [hclock]
        simp [V, hVzero]
      · have hlt : i.val < D.N := by have := i.isLt; omega
        simpa [heatedColumnWithShifts, columnHeatRow, columnRow, hi, hlt,
          Marked.extendedMean_zero] using (hbase.2.2.2 i).1
    · by_cases hi : i.val = D.N
      · have hei : i = Fin.last D.N := Fin.ext hi
        subst i
        have hm : Monotone (fun q : Level =>
            (ζ : ℝ) * fieldSpeed D.β D.ρ * (q : ℝ) +
              (1 - (ζ : ℝ)) * scalarSpeed D * V q) := by
          intro a b hab
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ b from hab)
              (mul_nonneg ζ.property.1 hc)
          · exact mul_le_mul_of_nonneg_left (hVmono hab)
              (mul_nonneg (sub_nonneg.mpr ζ.property.2) hdv)
        change Monotone (fun q => (columnHeatRow D ζ).clock (Fin.last D.N) q)
        simpa only [hclock] using hm
      · have hlt : i.val < D.N := by have := i.isLt; omega
        simp only [heatedColumnWithShifts, columnHeatRow, columnRow, hi, hlt, ↓reduceIte]
        intro a b hab
        exact mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ b from hab) hc
    · by_cases hi : i.val = D.N
      · have hei : i = Fin.last D.N := Fin.ext hi
        subst i
        refine ⟨‖(ζ : ℝ) * fieldSpeed D.β D.ρ‖₊ * 1 +
          ‖(1 - (ζ : ℝ)) * scalarSpeed D‖₊ * (1 * L), ?_⟩
        change LipschitzWith
          (‖(ζ : ℝ) * fieldSpeed D.β D.ρ‖₊ * 1 +
            ‖(1 - (ζ : ℝ)) * scalarSpeed D‖₊ * (1 * L))
          (fun q => (columnHeatRow D ζ).clock (Fin.last D.N) q)
        have hlip := ((lipschitzWith_smul
            ((ζ : ℝ) * fieldSpeed D.β D.ρ)).comp hlin).add
          ((lipschitzWith_smul
            ((1 - (ζ : ℝ)) * scalarSpeed D)).comp hVlip)
        simpa only [smul_eq_mul, Function.comp_apply, hclock] using hlip
      · have hlt : i.val < D.N := by have := i.isLt; omega
        refine ⟨‖fieldSpeed D.β D.ρ‖₊ * 1, ?_⟩
        have hcLip : LipschitzWith (‖fieldSpeed D.β D.ρ‖₊ * 1)
            (fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ)) := by
          convert (lipschitzWith_smul (fieldSpeed D.β D.ρ)).comp hlin using 1
          ext q
          simp [smul_eq_mul]
        simpa [heatedColumnWithShifts, columnHeatRow, columnRow, hi, hlt] using hcLip

private theorem heatedVariance_admissible (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) (rows : Marked.TrialRowsAdmissibleStatement)
    (ζ : Level) (keep : Fin D.N → Bool) (scale : ℝ) (hs : 0 ≤ scale) :
    AdmissibleRow (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0)) := by
  have hshift := heatClock_admissible D K tag hd rows ζ (fun _ => 0)
  rcases hshift with ⟨hspeed, hμ, _, hclock⟩
  have hbase := (rows D K tag hd.2.1 hd.2.2).2 0
  refine ⟨hspeed, hμ, ?_, ?_⟩
  · intro e
    simp only [heatedColumnWithVariances]
    by_cases he : e.val.2.val = D.N
    · have hi : e.val.1.val < D.N := by have := e.property; omega
      let i : Fin D.N := ⟨e.val.1.val, hi⟩
      simp only [dif_pos he]
      change 0 ≤ (fun j => if keep j then (ζ : ℝ) * scale else 0) i
      by_cases hk : keep i
      · simp [hk]
        exact mul_nonneg ζ.property.1 hs
      · simp [hk]
    · simp only [dif_neg he]
      exact hbase.2.2.1 e
  · simpa [heatedColumnWithVariances, heatedColumnWithShifts] using hclock

def oldEdge {n : ℕ} (e : Edge n) : Edge (n + 1) :=
  ⟨(e.val.1.castSucc, e.val.2.castSucc), e.property⟩

def lastIncidentEdge {n : ℕ} (i : Fin n) : Edge (n + 1) :=
  ⟨(i.castSucc, Fin.last n), i.isLt⟩

def splitOld {n : ℕ} (g : Couplings (n + 1)) : Couplings n :=
  fun e => g (oldEdge e)

def splitIncident {n : ℕ} (g : Couplings (n + 1)) : Fin n → ℝ :=
  fun i => g (lastIncidentEdge i)

def columnEdgeEquiv (n : ℕ) : Edge n ⊕ Fin n ≃ Edge (n + 1) :=
  Equiv.ofBijective (Sum.elim oldEdge lastIncidentEdge) (by
    constructor
    · rintro (e | i) (f | j) h
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext
          (Fin.ext (congrArg (fun k : Edge (n + 1) => k.val.1.val) h))
          (Fin.ext (congrArg (fun k : Edge (n + 1) => k.val.2.val) h))))
      · exact (e.val.2.isLt.ne (congrArg (fun k : Edge (n + 1) => k.val.2.val) h)).elim
      · exact (f.val.2.isLt.ne (congrArg (fun k : Edge (n + 1) => k.val.2.val) h.symm)).elim
      · exact congrArg Sum.inr
          (Fin.ext (congrArg (fun k : Edge (n + 1) => k.val.1.val) h))
    · intro e
      have he : e.val.1.val < e.val.2.val := e.property
      by_cases h : e.val.2.val = n
      · have hi : e.val.1.val < n := by omega
        exact ⟨Sum.inr ⟨_, hi⟩, Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext h.symm))⟩
      · have hj : e.val.2.val < n := by have := e.val.2.isLt; omega
        exact ⟨Sum.inl ⟨(⟨_, he.trans hj⟩, ⟨_, hj⟩), he⟩, rfl⟩)

private theorem couplingLaw_split (n : ℕ) :
    MeasurePreserving
      (fun g : Couplings (n + 1) => (splitOld g, splitIncident g))
      (couplingLaw (n + 1))
      ((couplingLaw n).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  have h₁ := (measurePreserving_piCongrLeft (fun _ : Edge (n + 1) => gaussianReal 0 1)
    (columnEdgeEquiv n)).symm (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (columnEdgeEquiv n))
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : Edge n ⊕ Fin n => gaussianReal 0 1)).comp h₁

private theorem couplingLaw_splitField (n : ℕ) :
    MeasurePreserving
      (fun g : Couplings (n + 1) => (splitOld g, WithLp.toLp 2 (splitIncident g)))
      (couplingLaw (n + 1)) ((couplingLaw n).prod (stdGaussian (Field n))) := by
  have hp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Field n)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) (stdGaussian (Field n)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ((MeasurePreserving.id (couplingLaw n)).prod hp).comp (couplingLaw_split n)

private theorem conditionalLaw_copy {n : ℕ} {R S : CascadeRow n} (g : Couplings n)
    (hμ : R.μ = S.μ) (hs : R.s = S.s) (hclock : R.clock = S.clock)
    (henergy : ∀ x σ, rowEnergy R g x σ = rowEnergy S g x σ)
    (q : ℕ → Level) :
    (∀ a x, rowPotential R g a x = rowPotential S g a x) ∧
    ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) x,
      treeContinuation R g q T x = treeContinuation S g q T x := by
  have field_eq (a : Level) (x : Fin n → ℝ) (w : VectorBrownianSample n) (b : Level) :
      edgeField R a x w b = edgeField S a x w b := by
    funext i
    simp only [edgeField, hclock]
  have grid_eq (a : Level) (k j : ℕ) (x : Fin n → ℝ) :
      gridPotential R g a k j x = gridPotential S g a k j x := by
    induction j generalizing x with
    | zero => simp only [gridPotential, henergy]
    | succ j ih => simp only [gridPotential, hμ, field_eq, ih]
  have potential_eq (a : Level) (x : Fin n → ℝ) :
      rowPotential R g a x = rowPotential S g a x := by
    simp only [rowPotential, grid_eq]
  have edge_eq (a b : Level) (x : Fin n → ℝ) : freshEdge R g a b x = freshEdge S g a b x := by
    simp only [freshEdge, hμ, hs, field_eq, potential_eq]
  refine ⟨potential_eq, ?_⟩
  intro d T x
  induction T generalizing x with
  | leaf => simp only [treeContinuation, rowGibbs, henergy]
  | fork T U ihT ihU => simp only [treeContinuation, ihT, ihU]
  | advance T ih => simp only [treeContinuation, edge_eq, field_eq, ih]

private theorem heatedColumn_copy (D : Trial) (ζ : Level) (v : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (schedule : ℕ → Level) :
    (∀ a x, rowPotential (heatedColumnWithVariances D ζ v) g a x =
      rowPotential (heatedColumnWithShifts D ζ (incidentShift D v g)) g a x) ∧
    ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) x,
      treeContinuation (heatedColumnWithVariances D ζ v) g schedule T x =
        treeContinuation (heatedColumnWithShifts D ζ (incidentShift D v g)) g schedule T x := by
  apply conditionalLaw_copy (R := heatedColumnWithVariances D ζ v)
    (S := heatedColumnWithShifts D ζ (incidentShift D v g)) g rfl rfl rfl _ schedule
  intro x σ
  simp only [rowEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hlt : e.val.1.val < e.val.2.val := e.property
  have hbound := e.val.2.isLt
  by_cases he : e.val.2.val = D.N
  · have hi : e.val.1.val < D.N := by omega
    have h1 : ¬ e.val.2.val < D.N := by omega
    have h2 : e.val.1.val < D.N ∧ e.val.2.val = D.N := ⟨hi, he⟩
    have hidx : columnIncidentEdge D ⟨e.val.1.val, hi⟩ = e := by
      apply Subtype.ext
      exact Prod.ext (Fin.ext rfl) (Fin.ext he.symm)
    simp only [heatedColumnWithVariances, heatedColumnWithShifts, columnHeatRow, columnRow,
      dite_eq_left he, dite_eq_left h2, ite_eq_right h1]
    simp only [incidentShift, hidx, Pi.zero_apply, add_zero, Real.sqrt_zero, zero_mul, zero_add]
  · have h : ¬ (e.val.1.val < D.N ∧ e.val.2.val = D.N) := fun h => he h.2
    simp only [heatedColumnWithVariances, heatedColumnWithShifts, columnHeatRow, columnRow,
      dite_eq_right he, dite_eq_right h]

def rebuildCoupling (n : ℕ) (h : Couplings n) (w : Field n) : Couplings (n + 1) :=
  fun e => Sum.elim h (fun i => w i) ((columnEdgeEquiv n).symm e)

private theorem symm_oldEdge (n : ℕ) (e : Edge n) :
    (columnEdgeEquiv n).symm (oldEdge e) = Sum.inl e :=
  (Equiv.symm_apply_eq _).2 rfl

private theorem symm_lastIncidentEdge (n : ℕ) (i : Fin n) :
    (columnEdgeEquiv n).symm (lastIncidentEdge i) = Sum.inr i :=
  (Equiv.symm_apply_eq _).2 rfl

private theorem rebuild_old (n : ℕ) (h : Couplings n) (w : Field n) (e : Edge n) :
    rebuildCoupling n h w (oldEdge e) = h e := by
  simp [rebuildCoupling, symm_oldEdge]

private theorem rebuild_incident (n : ℕ) (h : Couplings n) (w : Field n) (i : Fin n) :
    rebuildCoupling n h w (lastIncidentEdge i) = w i := by
  simp [rebuildCoupling, symm_lastIncidentEdge]

private theorem rebuild_split (n : ℕ) (g : Couplings (n + 1)) :
    rebuildCoupling n (splitOld g) (WithLp.toLp 2 (splitIncident g)) = g := by
  funext e
  obtain ⟨k, rfl⟩ := (columnEdgeEquiv n).surjective e
  rcases k with e' | i
  · show rebuildCoupling n (splitOld g) _ (oldEdge e') = g (oldEdge e')
    rw [rebuild_old]
    rfl
  · show rebuildCoupling n (splitOld g) _ (lastIncidentEdge i) = g (lastIncidentEdge i)
    rw [rebuild_incident]
    rfl

private theorem rebuild_of_lt (n : ℕ) (g : Couplings (n + 1)) (w : Field n) (e : Edge (n + 1))
    (he : e.val.2.val < n) :
    rebuildCoupling n (splitOld g) w e = g e := by
  obtain ⟨k, rfl⟩ := (columnEdgeEquiv n).surjective e
  rcases k with e' | i
  · show rebuildCoupling n (splitOld g) w (oldEdge e') = g (oldEdge e')
    rw [rebuild_old]
    rfl
  · exfalso
    have h2 : ((columnEdgeEquiv n) (Sum.inr i)).val.2.val = n := rfl
    omega

private theorem measurable_rebuild (n : ℕ) :
    Measurable (fun p : Couplings n × Field n => rebuildCoupling n p.1 p.2) := by
  apply measurable_pi_lambda
  intro e
  have key : ∀ k : Edge n ⊕ Fin n,
      Measurable (fun p : Couplings n × Field n => Sum.elim p.1 (fun i => p.2 i) k) := by
    intro k
    cases k with
    | inl e' => exact (measurable_pi_apply e').comp measurable_fst
    | inr i => exact (EuclideanSpace.proj i).continuous.measurable.comp measurable_snd
  exact key _

private theorem rowEnergy_congr {m : ℕ} (R : CascadeRow m) (g g' : Couplings m)
    (hg : ∀ e, Real.sqrt (R.bondVar e) * g e = Real.sqrt (R.bondVar e) * g' e)
    (x : Fin m → ℝ) (σ : Configuration m) : rowEnergy R g x σ = rowEnergy R g' x σ := by
  unfold rowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [hg e]

private theorem gridPotential_congr {m : ℕ} (R : CascadeRow m) (g g' : Couplings m)
    (hg : ∀ e, Real.sqrt (R.bondVar e) * g e = Real.sqrt (R.bondVar e) * g' e)
    (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a k j x = gridPotential R g' a k j x := by
  induction j generalizing x with
  | zero => simp only [gridPotential, rowEnergy_congr R g g' hg]
  | succ j ih => simp only [gridPotential, ih]

private theorem rowPotential_congr {m : ℕ} (R : CascadeRow m) (g g' : Couplings m)
    (hg : ∀ e, Real.sqrt (R.bondVar e) * g e = Real.sqrt (R.bondVar e) * g' e)
    (a : Level) (x : Fin m → ℝ) : rowPotential R g a x = rowPotential R g' a x := by
  simp only [rowPotential, gridPotential_congr R g g' hg]

private theorem freshEdge_congr {m : ℕ} (R : CascadeRow m) (g g' : Couplings m)
    (hg : ∀ e, Real.sqrt (R.bondVar e) * g e = Real.sqrt (R.bondVar e) * g' e)
    (a b : Level) (x : Fin m → ℝ) : freshEdge R g a b x = freshEdge R g' a b x := by
  simp only [freshEdge, rowPotential_congr R g g' hg]

private theorem treeContinuation_congr {m : ℕ} (R : CascadeRow m) (g g' : Couplings m)
    (hg : ∀ e, Real.sqrt (R.bondVar e) * g e = Real.sqrt (R.bondVar e) * g' e)
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ) :
    treeContinuation R g q T x = treeContinuation R g' q T x := by
  induction T generalizing x with
  | leaf => simp only [treeContinuation, rowGibbs, rowEnergy_congr R g g' hg]
  | fork T U ihT ihU => simp only [treeContinuation, ihT, ihU]
  | advance T ih => simp only [treeContinuation, freshEdge_congr R g g' hg, ih]

private theorem sqrt_congr_shift (D : Trial) (ζ : Level) (θ : Fin D.N → ℝ)
    (h : Couplings (D.N + 1)) (w : Field D.N) :
    ∀ e, Real.sqrt ((heatedColumnWithShifts D ζ θ).bondVar e) * h e =
      Real.sqrt ((heatedColumnWithShifts D ζ θ).bondVar e) *
        rebuildCoupling D.N (splitOld h) w e := by
  intro e
  by_cases he : e.val.2.val < D.N
  · rw [rebuild_of_lt D.N h w e he]
  · have hb : (heatedColumnWithShifts D ζ θ).bondVar e = 0 := by
      simp [heatedColumnWithShifts, columnRow, he]
    rw [hb, Real.sqrt_zero, zero_mul, zero_mul]

def thetaOf {n : ℕ} (keep : Fin n → Bool) (v : ℝ) (w : Field n) : Fin n → ℝ :=
  fun i => if keep i then Real.sqrt v * w i else 0

private theorem incidentShift_rebuild (D : Trial) (keep : Fin D.N → Bool) (v : ℝ)
    (h : Couplings (D.N + 1)) (w : Field D.N) :
    incidentShift D (fun i => if keep i then v else 0) (rebuildCoupling D.N (splitOld h) w) =
      thetaOf keep v w := by
  funext i
  simp only [incidentShift, thetaOf]
  show Real.sqrt (if keep i then v else 0) *
      rebuildCoupling D.N (splitOld h) w (lastIncidentEdge i) = _
  rw [rebuild_incident]
  by_cases hk : keep i <;> simp [hk]

private theorem row_transport (D : Trial) (ζ : Level) (v : ℝ) (keep : Fin D.N → Bool)
    (g : Couplings (D.N + 1)) (w : Field D.N) (sched : ℕ → Level) {d : ℕ}
    (T : FiniteTerminalGenealogy d) :
    rowPotential (heatedColumnWithVariances D ζ (fun i => if keep i then v else 0))
        (rebuildCoupling D.N (splitOld g) w) 0 0 =
      rowPotential (heatedColumnWithShifts D ζ (thetaOf keep v w)) g 0 0 ∧
    treeContinuation (heatedColumnWithVariances D ζ (fun i => if keep i then v else 0))
        (rebuildCoupling D.N (splitOld g) w) sched T 0 =
      treeContinuation (heatedColumnWithShifts D ζ (thetaOf keep v w)) g sched T 0 := by
  have hH := heatedColumn_copy D ζ (fun i => if keep i then v else 0)
    (rebuildCoupling D.N (splitOld g) w) sched
  rw [incidentShift_rebuild] at hH
  have hc := sqrt_congr_shift D ζ (thetaOf keep v w) g w
  constructor
  · rw [hH.1 0 0]
    exact (rowPotential_congr _ g _ hc 0 0).symm
  · rw [hH.2 T 0]
    exact (treeContinuation_congr _ g _ hc sched T 0).symm

set_option maxHeartbeats 1000000 in
theorem rawLaw_ratio {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernels : RowKernelStatement) (q : ℕ → Level) (hq0 : q 0 = 1) (hanti : Antitone q)
    (hqj : q j = 0) (T : FiniteTerminalGenealogy j)
    (F : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T → ℝ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ y, |F y| ≤ B) :
    (∫ w, F w.2 ∂rawLaw R q T) =
      (∫ g, Real.exp (R.s * rowPotential R g 0 0) *
          ∫ y, F y ∂treeContinuation R g q T 0 ∂(couplingLaw m)) / rootNormalizer R := by
  obtain ⟨h1, -, -, h4, h5, -, h7, h8⟩ := kernels m R hR
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  have hU := Marked.measurable_rowPotential R hc
  have : IsProbabilityMeasure (rowRoot R) := h1
  have : IsProbabilityMeasure (rawLaw R q T) := h8 j q T hq0 hanti hqj
  have hmk : ∀ d, IsMarkovKernel (rowScheduleKernel R q d) :=
    fun d => rowScheduleKernel_markov R q hc hU h5 hanti d
  have hap : ∀ d (z : Couplings m × (Fin m → ℝ)),
      rowScheduleKernel R q d z = freshEdge R z.1 (q (d+1)) (q d) z.2 :=
    fun d z => rowScheduleKernel_apply R q hc hU d z
  have hcomp := rawLaw_eq_compProd R q (rowScheduleKernel R q) hmk hap T
  have hκ : ∀ g : Couplings m,
      rowRootRecordKernel R q (rowScheduleKernel R q) T g = treeContinuation R g q T 0 := by
    intro g
    rw [rowRootRecordKernel, Kernel.comap_apply]
    exact rowRecordKernel_eq_treeContinuation R q (rowScheduleKernel R q) hmk hap T (g, 0)
  haveI hsf := rowRecordKernel_sfinite R q (rowScheduleKernel R q)
    (fun d => by haveI := hmk d; infer_instance) T
  have : IsSFiniteKernel (rowRootRecordKernel R q (rowScheduleKernel R q) T) :=
    Kernel.IsSFiniteKernel.comap _ _
  have hint : Integrable (fun w : Couplings m × FiniteTerminalGenealogy.Records
      (VectorBrownianSample m) (Configuration m) T => F w.2) (rawLaw R q T) := by
    refine Integrable.mono' (integrable_const B) (hF.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    simpa [Real.norm_eq_abs] using hB w.2
  rw [hcomp] at hint ⊢
  rw [Measure.integral_compProd hint]
  simp only [hκ]
  have hz : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hpot : Measurable (fun g : Couplings m => rowPotential R g 0 0) :=
    (Marked.measurable_rowPotential R hc).comp hz
  have hPm : Measurable (fun g : Couplings m => R.s * rowPotential R g 0 0) :=
    measurable_const.mul hpot
  have hdens : Measurable (fun g : Couplings m =>
      ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)) :=
    ((Real.measurable_exp.comp hPm).div_const _).ennreal_ofReal
  have hnn (g : Couplings m) : 0 ≤ Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R :=
    div_nonneg (Real.exp_nonneg _) h7.le
  rw [rowRoot, integral_withDensity_eq_integral_toReal_smul hdens
    (ae_of_all _ fun g => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  simp only [div_mul_eq_mul_div, integral_div]

theorem integrable_rootWeight_exp {m : ℕ} (R : CascadeRow m) (h7 : 0 < rootNormalizer R) :
    Integrable (fun g : Couplings m => Real.exp (R.s * rowPotential R g 0 0)) (couplingLaw m) := by
  by_contra hn
  have h0 := integral_undef hn
  unfold rootNormalizer at h7
  rw [h0] at h7
  exact lt_irrefl _ h7

theorem psi_measurable {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (hn : ∀ g a b x, a ≤ b → IsProbabilityMeasure (freshEdge R g a b x))
    (q : ℕ → Level) (hanti : Antitone q) (T : FiniteTerminalGenealogy j)
    (F : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T → ℝ)
    (hF : Measurable F) :
    Measurable (fun g : Couplings m => ∫ y, F y ∂treeContinuation R g q T 0) := by
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  have hU := Marked.measurable_rowPotential R hc
  have hmk : ∀ d, IsMarkovKernel (rowScheduleKernel R q d) :=
    fun d => rowScheduleKernel_markov R q hc hU hn hanti d
  have hap : ∀ d (z : Couplings m × (Fin m → ℝ)),
      rowScheduleKernel R q d z = freshEdge R z.1 (q (d+1)) (q d) z.2 :=
    fun d z => rowScheduleKernel_apply R q hc hU d z
  have hsf := rowRecordKernel_sfinite R q (rowScheduleKernel R q)
    (fun d => by haveI := hmk d; infer_instance) T
  have : IsSFiniteKernel (rowRootRecordKernel R q (rowScheduleKernel R q) T) :=
    Kernel.IsSFiniteKernel.comap _ _
  have hκ : ∀ g : Couplings m,
      rowRootRecordKernel R q (rowScheduleKernel R q) T g = treeContinuation R g q T 0 := by
    intro g
    rw [rowRootRecordKernel, Kernel.comap_apply]
    exact rowRecordKernel_eq_treeContinuation R q (rowScheduleKernel R q) hmk hap T (g, 0)
  have hm := (StronglyMeasurable.integral_kernel
    (κ := rowRootRecordKernel R q (rowScheduleKernel R q) T) hF.stronglyMeasurable).measurable
  have e : (fun g : Couplings m => ∫ y, F y ∂treeContinuation R g q T 0) =
      fun g => ∫ y, F y ∂rowRootRecordKernel R q (rowScheduleKernel R q) T g :=
    funext fun g => by rw [hκ g]
  rw [e]
  exact hm

theorem integrable_root_mul {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernels : RowKernelStatement) (q : ℕ → Level) (hq0 : q 0 = 1) (hanti : Antitone q)
    (T : FiniteTerminalGenealogy j)
    (F : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T → ℝ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ y, |F y| ≤ B) (h7 : 0 < rootNormalizer R) :
    Integrable (fun g : Couplings m =>
      Real.exp (R.s * rowPotential R g 0 0) * ∫ y, F y ∂treeContinuation R g q T 0)
      (couplingLaw m) := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := kernels m R hR
  have hexp := integrable_rootWeight_exp R h7
  have hΨ := psi_measurable R hR h5 q hanti T F hF
  refine hexp.mul_bdd hΨ.aestronglyMeasurable (c := B) (ae_of_all _ fun g => ?_)
  haveI : IsProbabilityMeasure (treeContinuation R g q T 0) := (h4 _ q T).2 hq0 hanti g 0
  have hb : ‖∫ y, F y ∂treeContinuation R g q T 0‖ ≤ B * 1 :=
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => by
      simpa [Real.norm_eq_abs] using hB y)).trans (by simp)
  simpa using hb

private theorem measurable_probe (D : Trial) : Measurable (columnProbeSpin D) :=
  measurable_of_finite _

private theorem spin_measurable (D : Trial) (q : Level) (test : SpinMoment) :
    Measurable (fun y : FiniteTerminalGenealogy.Records (VectorBrownianSample (D.N + 1))
      (Configuration (D.N + 1)) protectedTree =>
        spinMomentTest D q test ((0 : Couplings (D.N + 1)), y)) := by
  have hs := FiniteTerminalGenealogy.measurable_spins
    (E := VectorBrownianSample (D.N + 1)) (S := Configuration (D.N + 1)) protectedTree
  cases test with
  | active =>
    have h11 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).1.1) :=
      (measurable_fst.comp measurable_fst).comp hs
    have h12 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).1.2) :=
      (measurable_snd.comp measurable_fst).comp hs
    exact ((measurable_probe D).comp h11).mul ((measurable_probe D).comp h12)
  | prior =>
    have hp : Measurable (fun z : Configuration (D.N + 1) × Configuration (D.N + 1) =>
        centeredPairClip D q (columnOldSpins D z.1) (columnOldSpins D z.2)) :=
      measurable_of_finite _
    have h21 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).2.1) :=
      (measurable_fst.comp measurable_snd).comp hs
    have h22 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).2.2) :=
      (measurable_snd.comp measurable_snd).comp hs
    exact hp.comp (h21.prodMk h22)
  | joint =>
    have h11 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).1.1) :=
      (measurable_fst.comp measurable_fst).comp hs
    have h12 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).1.2) :=
      (measurable_snd.comp measurable_fst).comp hs
    have hp : Measurable (fun z : Configuration (D.N + 1) × Configuration (D.N + 1) =>
        centeredPairClip D q (columnOldSpins D z.1) (columnOldSpins D z.2)) :=
      measurable_of_finite _
    have h21 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).2.1) :=
      (measurable_fst.comp measurable_snd).comp hs
    have h22 : Measurable (fun y => (FiniteTerminalGenealogy.spins protectedTree y).2.2) :=
      (measurable_snd.comp measurable_snd).comp hs
    exact (((measurable_probe D).comp h11).mul ((measurable_probe D).comp h12)).mul
      (hp.comp (h21.prodMk h22))

private theorem centeredPairClip_bounded (D : Trial) (q : Level) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ τ : Configuration D.N, |centeredPairClip D q σ τ| ≤ B := by
  refine ⟨∑ σ, ∑ τ, |centeredPairClip D q σ τ|,
    Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => abs_nonneg _, fun σ τ => ?_⟩
  have h1 : |centeredPairClip D q σ τ| ≤ ∑ τ', |centeredPairClip D q σ τ'| :=
    Finset.single_le_sum (f := fun τ' => |centeredPairClip D q σ τ'|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have h2 : (∑ τ', |centeredPairClip D q σ τ'|) ≤ ∑ σ', ∑ τ', |centeredPairClip D q σ' τ'| :=
    Finset.single_le_sum (f := fun σ' => ∑ τ', |centeredPairClip D q σ' τ'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  exact h1.trans h2

private theorem spinSign_abs (s : Bool) : |Paper.spinSign s| = 1 := by
  cases s <;> norm_num [Paper.spinSign]

theorem spinMomentTest_bounded (D : Trial) (q : Level) (test : SpinMoment) :
    ∃ B : ℝ, ∀ y : FiniteTerminalGenealogy.Records (VectorBrownianSample (D.N + 1))
      (Configuration (D.N + 1)) protectedTree,
        |spinMomentTest D q test ((0 : Couplings (D.N + 1)), y)| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := centeredPairClip_bounded D q
  refine ⟨1 + B, fun y => ?_⟩
  have hA : |columnActive D ((0 : Couplings (D.N + 1)), y)| ≤ 1 := by
    unfold columnActive
    simp only [abs_mul, columnProbeSpin, spinSign_abs]
    norm_num
  have hP : |columnProtected D q ((0 : Couplings (D.N + 1)), y)| ≤ B := hB _ _
  cases test with
  | active => show |columnActive D _| ≤ 1 + B; linarith
  | prior => show |columnProtected D q _| ≤ 1 + B; linarith
  | joint =>
    show |columnActive D _ * columnProtected D q _| ≤ 1 + B
    rw [abs_mul]
    have := mul_le_mul hA hP (abs_nonneg _) zero_le_one
    linarith

theorem protectedSchedule_antitone (p q : Level) (hqp : q ≤ p) :
    Antitone (protectedSchedule p q) := by
  intro a b hab
  have hp : (p : ℝ) ≤ 1 := p.property.2
  have hq0 : (0 : ℝ) ≤ q := q.property.1
  have hqp' : (q : ℝ) ≤ p := Subtype.coe_le_coe.mpr hqp
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hq1 : (q : ℝ) ≤ 1 := by linarith
  apply Subtype.coe_le_coe.mp
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    simp only [protectedSchedule] <;> first | omega | simp_all | linarith

theorem split_integral (n : ℕ) (Kq : Couplings (n + 1) → ℝ) (hKq : Measurable Kq)
    (hint : Integrable Kq (couplingLaw (n + 1)))
    (K : Field n → Couplings (n + 1) → ℝ)
    (hK : ∀ (w : Field n) (g : Couplings (n + 1)), K w g = Kq (rebuildCoupling n (splitOld g) w)) :
    (∫ g, Kq g ∂(couplingLaw (n + 1))) =
      ∫ w, (∫ g, K w g ∂(couplingLaw (n + 1))) ∂(stdGaussian (Field n)) := by
  have hMP := couplingLaw_splitField n
  have hfst : MeasurePreserving (fun g : Couplings (n + 1) => splitOld g)
      (couplingLaw (n + 1)) (couplingLaw n) :=
    (measurePreserving_fst).comp hMP
  have hΦ : Measurable (fun p : Couplings n × Field n => Kq (rebuildCoupling n p.1 p.2)) :=
    hKq.comp (measurable_rebuild n)
  have hint' : Integrable (fun p : Couplings n × Field n => Kq (rebuildCoupling n p.1 p.2))
      ((couplingLaw n).prod (stdGaussian (Field n))) := by
    rw [← hMP.map_eq, integrable_map_measure hΦ.aestronglyMeasurable
      hMP.measurable.aemeasurable]
    simpa [Function.comp_def, rebuild_split] using hint
  calc (∫ g, Kq g ∂(couplingLaw (n + 1)))
      = ∫ g, Kq (rebuildCoupling n (splitOld g) (WithLp.toLp 2 (splitIncident g)))
          ∂(couplingLaw (n + 1)) := by
        simp only [rebuild_split]
    _ = ∫ p, Kq (rebuildCoupling n p.1 p.2) ∂((couplingLaw n).prod (stdGaussian (Field n))) := by
        rw [← hMP.map_eq, integral_map hMP.measurable.aemeasurable
          hΦ.aestronglyMeasurable]
    _ = ∫ w, ∫ h, Kq (rebuildCoupling n h w) ∂(couplingLaw n) ∂(stdGaussian (Field n)) :=
        integral_prod_symm _ hint'
    _ = ∫ w, ∫ g, Kq (rebuildCoupling n (splitOld g) w) ∂(couplingLaw (n + 1))
          ∂(stdGaussian (Field n)) := by
        congr 1
        funext w
        have hsec : Measurable (fun h : Couplings n => Kq (rebuildCoupling n h w)) :=
          hKq.comp ((measurable_rebuild n).comp (measurable_id.prodMk measurable_const))
        rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable
          hsec.aestronglyMeasurable]
    _ = ∫ w, (∫ g, K w g ∂(couplingLaw (n + 1))) ∂(stdGaussian (Field n)) := by
        congr 1
        funext w
        congr 1
        funext g
        rw [hK]

abbrev ProtRecords (m : ℕ) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) protectedTree

def protF (D : Trial) (q : Level) (test : SpinMoment) : ProtRecords (D.N + 1) → ℝ :=
  fun y => spinMomentTest D q test ((0 : Couplings (D.N + 1)), y)

def shiftNum (D : Trial) (ζ : Level) (sched : ℕ → Level) (F : ProtRecords (D.N + 1) → ℝ)
    (θ : Fin D.N → ℝ) : ℝ :=
  ∫ g, Real.exp ((heatedColumnWithShifts D ζ θ).s *
      rowPotential (heatedColumnWithShifts D ζ θ) g 0 0) *
    ∫ y, F y ∂treeContinuation (heatedColumnWithShifts D ζ θ) g sched protectedTree 0
    ∂couplingLaw (D.N + 1)

def shiftDen (D : Trial) (ζ : Level) (θ : Fin D.N → ℝ) : ℝ :=
  rootNormalizer (heatedColumnWithShifts D ζ θ)

theorem shift_ratio (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) (rows : Marked.TrialRowsAdmissibleStatement)
    (kernels : RowKernelStatement) (ζ : Level) (sched : ℕ → Level) (hq0 : sched 0 = 1)
    (hanti : Antitone sched) (hqj : sched 3 = 0)
    (F : ProtRecords (D.N + 1) → ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ y, |F y| ≤ B)
    (θ : Fin D.N → ℝ) :
    (∫ w, F w.2 ∂rawLaw (heatedColumnWithShifts D ζ θ) sched protectedTree) =
      shiftNum D ζ sched F θ / shiftDen D ζ θ :=
  rawLaw_ratio _ (heatClock_admissible D K tag hd rows ζ θ) kernels sched hq0 hanti hqj
    protectedTree F hF B hB

set_option maxHeartbeats 1000000 in
theorem measurable_rowPot_zero {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun g : Couplings m => rowPotential R g 0 0) := by
  have hz : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  exact (Marked.measurable_rowPotential R hc).comp hz

set_option maxHeartbeats 1000000 in
theorem mixture_core (rows : Marked.TrialRowsAdmissibleStatement) (kernels : RowKernelStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hd : sourceTestDomain D K tag)
    (p q : Level) (hpq : orderedOriginals D p q)
    (keep : Fin D.N → Bool) (scale : ℝ) (hs : 0 ≤ scale) (ζ : Level) (test : SpinMoment) :
    (∫ w, spinMomentTest D q test w ∂rawLaw
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
        (protectedSchedule p q) protectedTree) =
      cavityRowWeightedAverage
        (fun x => retimedNormalizer D ((ζ : ℝ) * incidentVariance D, shiftMask keep x))
        (fun x => retimedMoment D p q test ((ζ : ℝ) * incidentVariance D, shiftMask keep x))
        ((ζ : ℝ) * scale) := by
  have hq0 : protectedSchedule p q 0 = 1 := rfl
  have hanti : Antitone (protectedSchedule p q) := protectedSchedule_antitone p q hpq.2.2
  have hqj : protectedSchedule p q 3 = 0 := rfl
  have hR := heatedVariance_admissible D K tag hd rows ζ keep scale hs
  obtain ⟨B, hB⟩ := spinMomentTest_bounded D q test
  have hFm : Measurable (protF D q test) := spin_measurable D q test
  obtain ⟨-, -, -, h4, h5, -, h7, -⟩ := kernels (D.N + 1) _ hR
  have hc : ∀ i, Measurable ((heatedColumnWithVariances D ζ
      (fun i => if keep i then (ζ : ℝ) * scale else 0)).clock i) :=
    fun i => (hR.2.2.2 i).2.1.measurable

  have hw : (∫ w, spinMomentTest D q test w ∂rawLaw
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
        (protectedSchedule p q) protectedTree) =
      ∫ w, protF D q test w.2 ∂rawLaw
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
        (protectedSchedule p q) protectedTree := by
    congr 1
    funext w
    cases test <;> rfl
  rw [hw, rawLaw_ratio _ hR kernels _ hq0 hanti hqj protectedTree (protF D q test) hFm B hB]
  have hpotR := measurable_rowPot_zero _ hc
  have hKqm : Measurable (fun g : Couplings (D.N + 1) =>
      Real.exp ((heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0)).s *
        rowPotential (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
          g 0 0) *
      ∫ y, protF D q test y ∂treeContinuation
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0)) g
        (protectedSchedule p q) protectedTree 0) :=
    (Real.measurable_exp.comp (measurable_const.mul hpotR)).mul
      (psi_measurable _ hR h5 _ hanti protectedTree (protF D q test) hFm)
  have hKqi : Integrable (fun g : Couplings (D.N + 1) =>
      Real.exp ((heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0)).s *
        rowPotential (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
          g 0 0) *
      ∫ y, protF D q test y ∂treeContinuation
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0)) g
        (protectedSchedule p q) protectedTree 0) (couplingLaw (D.N + 1)) :=
    integrable_root_mul _ hR kernels _ hq0 hanti protectedTree (protF D q test) hFm B hB h7
  have hNum : (∫ g, Real.exp ((heatedColumnWithVariances D ζ
        (fun i => if keep i then (ζ : ℝ) * scale else 0)).s *
        rowPotential (heatedColumnWithVariances D ζ
          (fun i => if keep i then (ζ : ℝ) * scale else 0)) g 0 0) *
      ∫ y, protF D q test y ∂treeContinuation (heatedColumnWithVariances D ζ
        (fun i => if keep i then (ζ : ℝ) * scale else 0)) g (protectedSchedule p q)
        protectedTree 0 ∂(couplingLaw (D.N + 1))) =
      ∫ w, shiftNum D ζ (protectedSchedule p q) (protF D q test)
        (thetaOf keep ((ζ : ℝ) * scale) w) ∂(stdGaussian (Field D.N)) :=
    split_integral D.N _ hKqm hKqi
      (fun w g => Real.exp ((heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) w)).s *
        rowPotential (heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) w)) g 0 0) *
        ∫ y, protF D q test y ∂treeContinuation
          (heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) w)) g
          (protectedSchedule p q) protectedTree 0)
      (fun w g => by
        obtain ⟨h1, h2⟩ := row_transport D ζ ((ζ : ℝ) * scale) keep g w
          (protectedSchedule p q) protectedTree
        simp only [h1, h2]
        rfl)
  have hDen : rootNormalizer (heatedColumnWithVariances D ζ
        (fun i => if keep i then (ζ : ℝ) * scale else 0)) =
      ∫ w, shiftDen D ζ (thetaOf keep ((ζ : ℝ) * scale) w) ∂(stdGaussian (Field D.N)) :=
    split_integral D.N (fun g : Couplings (D.N + 1) => Real.exp
        ((heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0)).s *
          rowPotential (heatedColumnWithVariances D ζ
            (fun i => if keep i then (ζ : ℝ) * scale else 0)) g 0 0))
      (Real.measurable_exp.comp (measurable_const.mul hpotR))
      (integrable_rootWeight_exp _ h7)
      (fun w g => Real.exp ((heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) w)).s *
        rowPotential (heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) w)) g 0 0))
      (fun w g => by
        obtain ⟨h1, -⟩ := row_transport D ζ ((ζ : ℝ) * scale) keep g w
          (protectedSchedule p q) protectedTree
        simp only [h1]
        rfl)
  have hθ : ∀ z : Field D.N,
      (fun i => shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z) i) =
        thetaOf keep ((ζ : ℝ) * scale) z := by
    intro z
    funext i
    simp [shiftMask_apply, thetaOf, PiLp.smul_apply, smul_eq_mul]
  have hpos : ∀ θ : Fin D.N → ℝ, 0 < shiftDen D ζ θ := fun θ =>
    (kernels (D.N + 1) _ (heatClock_admissible D K tag hd rows ζ θ)).2.2.2.2.2.2.1
  have hZ : ∀ z : Field D.N,
      retimedNormalizer D ((ζ : ℝ) * incidentVariance D,
        shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z)) =
        shiftDen D ζ (thetaOf keep ((ζ : ℝ) * scale) z) := by
    intro z
    have hrow : retimedShiftRow D ((ζ : ℝ) * incidentVariance D)
        (shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z)) =
        heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) z) := by
      rw [retimedShiftRow_eq_heatedColumnWithShifts, hθ z]
    show rootNormalizer (retimedShiftRow D ((ζ : ℝ) * incidentVariance D)
      (shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z))) = _
    rw [hrow]
    rfl
  have hconv : ∀ θ : Fin D.N → ℝ,
      (∫ w, spinMomentTest D q test w ∂rawLaw (heatedColumnWithShifts D ζ θ)
        (protectedSchedule p q) protectedTree) =
      ∫ w, protF D q test w.2 ∂rawLaw (heatedColumnWithShifts D ζ θ)
        (protectedSchedule p q) protectedTree := by
    intro θ
    congr 1
    funext w
    cases test <;> rfl
  have hff : ∀ z : Field D.N,
      retimedMoment D p q test ((ζ : ℝ) * incidentVariance D,
        shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z)) =
        shiftNum D ζ (protectedSchedule p q) (protF D q test) (thetaOf keep ((ζ : ℝ) * scale) z) /
          shiftDen D ζ (thetaOf keep ((ζ : ℝ) * scale) z) := by
    intro z
    have hrow : retimedShiftRow D ((ζ : ℝ) * incidentVariance D)
        (shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z)) =
        heatedColumnWithShifts D ζ (thetaOf keep ((ζ : ℝ) * scale) z) := by
      rw [retimedShiftRow_eq_heatedColumnWithShifts, hθ z]
    show (∫ w, spinMomentTest D q test w ∂rawLaw (retimedShiftRow D ((ζ : ℝ) * incidentVariance D)
      (shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z))) (protectedSchedule p q) protectedTree) = _
    rw [hrow, hconv]
    exact shift_ratio D K tag hd rows kernels ζ (protectedSchedule p q) hq0 hanti hqj
      (protF D q test) hFm B hB _
  have hZff : ∀ z : Field D.N,
      retimedNormalizer D ((ζ : ℝ) * incidentVariance D,
        shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z)) *
      retimedMoment D p q test ((ζ : ℝ) * incidentVariance D,
        shiftMask keep (Real.sqrt ((ζ : ℝ) * scale) • z)) =
        shiftNum D ζ (protectedSchedule p q) (protF D q test)
          (thetaOf keep ((ζ : ℝ) * scale) z) := by
    intro z
    rw [hZ z, hff z]
    have := (hpos (thetaOf keep ((ζ : ℝ) * scale) z)).ne'
    field_simp
  unfold cavityRowWeightedAverage cavityRowHeat
  simp only [hZff]
  simp only [hZ]
  rw [hNum, hDen]

end SKUpper.ColumnHeat

public theorem SKUpper.W.K_III_5_retimed_moment_mixture_V3_9af3ebac524c.main :
    SKUpper.Marked.TrialRowsAdmissibleStatement → SKUpper.RowKernelStatement →
      SKUpper.ColumnHeat.RetimedMomentMixtureV3Statement := by
  intro rows kernels D K tag hd p q hpq keep scale hs ζ test
  exact SKUpper.ColumnHeat.mixture_core rows kernels D K tag hd p q hpq keep scale hs ζ test
