module
public import UQExteriorContinuity
public import UQExteriorFrozen
public import UQCutoff

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

variable {X : Type}

def exteriorValid (q : Level) (old x y : X) (U : CompactTree X) : Prop :=
  Sites.Before q U ∧ U.labels.count old = 1 ∧ U.labels.count x = 1 ∧ U.labels.count y = 1

def sameChildPhysical (D : Trial) (q p b : Level) (old x y : X)
    (G : Sample D × Configuration D.N → ℝ) (U : CompactTree X) : ℝ :=
  if exteriorValid q old x y U then
    rawExteriorPayoff D q p (shapeOf U).1 (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) old x y G
  else frozenExteriorPayoff D q p b G

private theorem before_realize_meas (q : Level) (T : CompactShape X) :
    MeasurableSet {t : clocks T | Sites.Before q (CompactShape.realize T t)} := by
  cases T with
  | leaf A =>
    have h : ∀ t : clocks (.leaf (X := X) A), Sites.Before q (CompactShape.realize (.leaf A) t) := by
      intro t a P h
      contradiction
    simp [h]
  | fork P =>
    have h : {t : clocks (.fork P) | Sites.Before q (CompactShape.realize (.fork P) t)} =
        {t : clocks (.fork P) | q < t.1} := by
      ext t
      change (∀ a S, CompactTree.fork t.1 (realizeForest P t.2) = .fork a S → q < a) ↔ q < t.1
      exact ⟨fun hr => hr _ _ rfl,fun ht _ _ e => (CompactTree.fork.inj e).1 ▸ ht⟩
    rw [h]
    exact measurableSet_lt measurable_const measurable_fst

theorem sameChildPhysical_measurable (D : Trial) (hρ : 0 < D.ρ) (q p b : Level)
    (old x y : X) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G)
    {L : ℝ} (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) :
    TreeTestMeasurable (fun (_ : Unit) => sameChildPhysical D q p b old x y G) := by
  intro T
  let _ := clockBorel T
  let _ := clockSecondCountable T
  let f (t : clocks T) := rawExteriorPayoff D q p T (CompactShape.clip q T t) old x y G
  have hf : Measurable f := (rawExteriorPayoff_clip_continuous D hρ q p T old x y hG hL hGb).measurable
  have he (t : clocks T) : exteriorValid q old x y (CompactShape.realize T t) ↔
      Sites.Before q (CompactShape.realize T t) ∧ (shapeLabels T).count old = 1 ∧
        (shapeLabels T).count x = 1 ∧ (shapeLabels T).count y = 1 := by
    simp only [exteriorValid,labels_realize]
  have hLabel : MeasurableSet {z : Unit × clocks T |
      (shapeLabels T).count old = 1 ∧ (shapeLabels T).count x = 1 ∧ (shapeLabels T).count y = 1} := by
    by_cases h : (shapeLabels T).count old = 1 ∧
        (shapeLabels T).count x = 1 ∧ (shapeLabels T).count y = 1 <;> simp [h]
  have hg : MeasurableSet {z : Unit × clocks T | exteriorValid q old x y (CompactShape.realize T z.2)} := by
    simp_rw [he]
    exact (before_realize_meas q T |>.preimage measurable_snd).inter hLabel
  have hEq (t : clocks T) : sameChildPhysical D q p b old x y G (CompactShape.realize T t) =
      (if exteriorValid q old x y (CompactShape.realize T t) then f t else frozenExteriorPayoff D q p b G) := by
    unfold sameChildPhysical f
    rw [shapeOf_realize]
  change Measurable (fun z : Unit × clocks T => sameChildPhysical D q p b old x y G (CompactShape.realize T z.2))
  simp_rw [hEq]
  exact Measurable.ite hg (hf.comp measurable_snd) measurable_const

private theorem quiet_cutoff_ordered {q b : Level} (U : CompactTree X)
    (hBefore : Sites.Before q U) (hQuiet : U.windowForks (Ioc q b) = 0) :
    clockOrdered b (shapeOf U).1 (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) := by
  cases U with
  | leaf A => trivial
  | fork r P =>
    have hr : q < r := hBefore r P rfl
    have hrb : b ≤ r := by
      by_contra! hn
      have he : r ∈ (CompactTree.fork r P).windowForks (Ioc q b) :=
        ((CompactTree.fork r P).mem_windowForks (Ioc q b) r).mpr
          ⟨⟨hr,hn.le⟩,by simp [CompactTree.forkNodes]⟩
      rw [hQuiet] at he
      exact Multiset.notMem_zero _ he
    exact ⟨hrb.trans (le_max_right _ _),(clip_ordered q (shapeOf (.fork r P)).1 (shapeOf (.fork r P)).2).2⟩

set_option maxHeartbeats 1200000 in
theorem same_exterior_child_raw_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H)
    (old x y : X) (keep : X → Bool) (hOld : keep old = false) (hx : keep x = true) (hy : keep y = true)
    (z : ℝ) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ}
    (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    let T := 8*physicalThermalSquare D q+2*R
    let S (U : CompactTree X) := maskedScalarTree D.β (imageProfile D) (varianceMap D q) keep
      (U.retimeClocks (varianceMap D)) z
    |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
        (fun U => sameChildPhysical D q p b old x y G U*S U)| ≤
      L*(T*(cdf D q+40000*(freeMeasure D).real (Ioc q b))+20000*Real.sqrt R*Real.sqrt T) := by
  intro R T S
  let F := sameChildPhysical D q p b old x y G
  let Z := frozenExteriorPayoff D q p b G
  have hZ : |Z| ≤ L*T :=
    frozenExteriorPayoff_price D hN hρ hqp hqb hu hv hSince hCDF hWidth hL hGb
  have hT₀ : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  have hC := exterior_mean_thermal_clock D hN hρ hqp hqb hu hv hSince hCDF hWidth
  have hR₀ : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans hC.1
  have hT : 0 ≤ T := by unfold T; positivity
  have hSmall : 4*physicalThermalSquare D q ≤ T := by unfold T; linarith only [hT₀,hR₀]
  have hCold (U : CompactTree X) : |F U-Z| ≤ 2*L*T := by
    by_cases hU : exteriorValid q old x y U
    · unfold F sameChildPhysical
      rw [ite_eq_left hU]
      let A := shapeOf U
      have hA : shapeLabels A.1 = U.labels := by rw [← labels_realize A.1 A.2,realize_shapeOf]
      have hxs : (shapeLabels A.1).count x = 1 := by exact hA ▸ hU.2.2.1
      have hys : (shapeLabels A.1).count y = 1 := by exact hA ▸ hU.2.2.2
      have h := rawExteriorPayoff_thermal D hN hρ hqp A.1 (CompactShape.clip q A.1 A.2) (clip_ordered q A.1 A.2)
        old x y hxs hys hG hL hGb
      exact (abs_sub _ _).trans ((add_le_add (h.trans (mul_le_mul_of_nonneg_left hSmall hL)) hZ).trans_eq (by ring))
    · unfold F sameChildPhysical
      rw [ite_eq_right hU]
      change |Z-Z| ≤ _
      rw [sub_self,abs_zero]
      positivity
  have hGood (U : CompactTree X) (hQuiet : U.windowForks (Ioc q b) = 0) :
      |F U-Z| ≤ 2*L*Real.sqrt R*Real.sqrt T := by
    by_cases hU : exteriorValid q old x y U
    · unfold F sameChildPhysical
      rw [ite_eq_left hU]
      let A := shapeOf U
      have hA : shapeLabels A.1 = U.labels := by rw [← labels_realize A.1 A.2,realize_shapeOf]
      have hos : (shapeLabels A.1).count old = 1 := by exact hA ▸ hU.2.1
      have hxs : (shapeLabels A.1).count x = 1 := by exact hA ▸ hU.2.2.1
      have hys : (shapeLabels A.1).count y = 1 := by exact hA ▸ hU.2.2.2
      exact rawExteriorPayoff_replace D hN hρ hqp hqb hu hv hSince hCDF hWidth A.1 (CompactShape.clip q A.1 A.2)
        (quiet_cutoff_ordered U hU.1 hQuiet) old x y hos hxs hys hG hL hGb
    · unfold F sameChildPhysical
      rw [ite_eq_right hU]
      change |Z-Z| ≤ _
      rw [sub_self,abs_zero]
      positivity
  have h := same_exterior_child_summed_price D clock mass atomless q keep old x y hOld hx hy z
    (Ioc q b) measurableSet_Ioc F (sameChildPhysical_measurable D hρ q p b old x y hG hL hGb) Z
    (by positivity : 0 ≤ 2*L*T) (by positivity : 0 ≤ 2*L*Real.sqrt R*Real.sqrt T) hCold hGood
  have ha : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  refine h.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hZ ha) _).trans_eq ?_)
  ring

end
end SKSharp.UpperFlank
