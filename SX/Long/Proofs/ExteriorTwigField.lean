module
public import SX.Long.Statements.ExteriorTwig
public import ShortThermalCurrentLater
public import KRetainedDoubleIntegrate
public import KSitesSpineProjection
public import UNearMaskReceipts

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Long.Proofs

open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig
open SKSharp.Heat SKSharp.Scalar CompactShape
open SKSharp.Long.Exterior (uScale)

private theorem quietCutoffOrderedAt {X : Type} {q b : Level} (U : CompactTree X)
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
    exact ⟨hrb.trans (le_max_right _ _),
      (clip_ordered q (shapeOf (.fork r P)).1 (shapeOf (.fork r P)).2).2⟩

private theorem exteriorScalarRetainedMeasAt {X : Type} (D : Trial)
    (clock : VarianceClockGeometry D) (γ : ℝ) (q : Level) (keep : X → Bool) (z : ℝ) :
    TreeTestMeasurable (fun (_ : Unit) U =>
      maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
        (U.retimeClocks (varianceMap D)) z) := by
  have h := maskedScalarTree_borel γ (imageProfile D) (varianceMap D q) keep (X := X)
  have hφ := (CompactRow.trialVarianceClock_properties D clock).1
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  have hz : Measurable (fun r : Unit × clocks T => (z,mapClocks (varianceMap D) T r.2)) :=
    measurable_const.prodMk ((continuous_mapClocks hφ T).measurable.comp measurable_snd)
  simpa only [Function.comp_def,realize_mapClocks_retime] using (h T).comp hz

private theorem sameExteriorChildSummedPriceAt {X : Type} (D : Trial)
    (clock : VarianceClockGeometry D) (_mass : VarianceClockMassTransport D)
    (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    (γ : ℝ) (q : Level) (keep : X → Bool) (old x y : X)
    (z : ℝ)
    (J : Set Level) (hJ : MeasurableSet J)
    (F : CompactTree X → ℝ) (hF : TreeTestMeasurable (fun (_ : Unit) => F))
    (frozen : ℝ) {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hCold : ∀ T, |F T-frozen| ≤ B)
    (hGood : ∀ T, T.windowForks J = 0 → |F T-frozen| ≤ G)
    (hScalar : (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
      (fun U => maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
        (U.retimeClocks (varianceMap D)) z) ∈ Icc 0 (cdf D q)) :
    let S (U : CompactTree X) := maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
      (U.retimeClocks (varianceMap D)) z
    |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y] (fun U => F U*S U)| ≤
      20000*B*(freeMeasure D).real J+10000*G+ |frozen| * cdf D q := by
  intro S
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let T := CompactTree.twig old
  let U (V : CompactTree X) := F V*S V
  let V (V : CompactTree X) := frozen*S V
  let E (V : CompactTree X) := (F V-frozen)*S V
  have hS := exteriorScalarRetainedMeasAt D clock γ q keep z
  have hU : TreeTestMeasurable (fun (_ : Unit) => U) := fun A => (hF A).mul (hS A)
  have hV : TreeTestMeasurable (fun (_ : Unit) => V) := fun A => (hS A).const_mul _
  have hE : TreeTestMeasurable (fun (_ : Unit) => E) := fun A => ((hF A).sub_const _).mul (hS A)
  have hs (V : CompactTree X) : |S V| ≤ 1 :=
    (scalarTreeValue_control γ (imageProfile D)
      (selectTreeMarks keep (V.retimeClocks (varianceMap D))) (varianceMap D q)).2 z
  have hErr (V : CompactTree X) : |E V| ≤ |F V-frozen| := by
    change |(F V-frozen)*S V| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hs V)
  have hMass : D.s+ν.real univ ≤ 1 := (Sites.freeMass D).le
  have hp := exterior_twig_run_price q old x y ν atomless D.s D.floorRange.1.le hMass
    J hJ E hE hB hG (fun V => (hErr V).trans (hCold V)) (fun V h => (hErr V).trans (hGood V h))
  have hFree : w.free.real univ ≤ 1 := by change ν.real univ ≤ 1; linarith [D.floorRange.1]
  have hw := CompactTree.bounded_one w (CompactWeights.ofFree_cdf_eq D.s ν atomless)
    hFree (CompactWeights.ofFree_cdf_range D.s ν D.floorRange.1.le hMass)
  have hVb (W : CompactTree X) : ‖V W‖ ≤ |frozen| := by
    change ‖frozen*S W‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hs W)
  have hUb (W : CompactTree X) : ‖U W‖ ≤ B+|frozen| := by
    have h := abs_add_le (E W) (V W)
    have he : E W+V W = U W := by dsimp [E,V,U]; ring
    rw [he,← Real.norm_eq_abs (V W)] at h
    rw [Real.norm_eq_abs]
    exact h.trans (add_le_add ((hErr W).trans (hCold W)) (hVb W))
  have hLin := T.run_static_sub w hw (add_nonneg hB (abs_nonneg _))
    (CompactWeights.ofFree_left_measurable D.s ν) (CompactWeights.ofFree_right_measurable D.s ν)
    q [x,y] U V hU hV hUb hVb
  have hEq : (fun W => U W-V W) = E := by
    ext W
    dsimp [U,V,E]
    ring
  rw [hEq] at hLin
  change |T.run w q [x,y] U| ≤ _
  have hfrozen : |T.run w q [x,y] V| ≤ |frozen| * cdf D q := by
    unfold V
    rw [CompactTree.run_mulConst,abs_mul]
    change T.run w q [x,y] S ∈ Icc 0 (cdf D q) at hScalar
    rw [abs_of_nonneg hScalar.1]
    exact mul_le_mul_of_nonneg_left hScalar.2 (abs_nonneg _)
  rw [show T.run w q [x,y] U=T.run w q [x,y] E+T.run w q [x,y] V by rw [hLin,sub_add_cancel]]
  exact (abs_add_le _ _).trans (add_le_add hp hfrozen)

private theorem sameExteriorChildRawPriceAt (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H)
    (old x y : X) (keep : X → Bool) (z γ : ℝ)
    (hScalar : (CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
      (fun U => maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
        (U.retimeClocks (varianceMap D)) z) ∈ Icc 0 (cdf D q))
    {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ}
    (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) :
    let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
    let T := 8*physicalThermalSquare D q+2*R
    |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
        (fun U => sameChildPhysical D q p b old x y G U *
          maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
            (U.retimeClocks (varianceMap D)) z)| ≤
      L*(T*(cdf D q+40000*(freeMeasure D).real (Ioc q b))+20000*Real.sqrt R*Real.sqrt T) := by
  intro R T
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
      have hxs : @Multiset.count X (Classical.decEq X) x (shapeLabels A.1) = 1 := by
        rw [hA]
        exact hU.2.2.1
      have hys : @Multiset.count X (Classical.decEq X) y (shapeLabels A.1) = 1 := by
        rw [hA]
        exact hU.2.2.2
      have h := rawExteriorPayoff_thermal D hN hρ hqp A.1 (CompactShape.clip q A.1 A.2)
        (clip_ordered q A.1 A.2) old x y hxs hys hG hL hGb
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
      have hos : @Multiset.count X (Classical.decEq X) old (shapeLabels A.1) = 1 := by
        rw [hA]
        exact hU.2.1
      have hxs : @Multiset.count X (Classical.decEq X) x (shapeLabels A.1) = 1 := by
        rw [hA]
        exact hU.2.2.1
      have hys : @Multiset.count X (Classical.decEq X) y (shapeLabels A.1) = 1 := by
        rw [hA]
        exact hU.2.2.2
      exact rawExteriorPayoff_replace D hN hρ hqp hqb hu hv hSince hCDF hWidth A.1
        (CompactShape.clip q A.1 A.2) (quietCutoffOrderedAt U hU.1 hQuiet)
        old x y hos hxs hys hG hL hGb
    · unfold F sameChildPhysical
      rw [ite_eq_right hU]
      change |Z-Z| ≤ _
      rw [sub_self,abs_zero]
      positivity
  have h := sameExteriorChildSummedPriceAt D clock mass atomless γ q keep old x y z
    (Ioc q b) measurableSet_Ioc F (sameChildPhysical_measurable D hρ q p b old x y hG hL hGb)
    Z (by positivity : 0 ≤ 2*L*T) (by positivity : 0 ≤ 2*L*Real.sqrt R*Real.sqrt T)
    hCold hGood hScalar
  change |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
    (fun U => F U * maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
      (U.retimeClocks (varianceMap D)) z)| ≤ _
  have hzCDF : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  have hZcdf : |Z| * cdf D q ≤ L*T*cdf D q := mul_le_mul_of_nonneg_right hZ hzCDF
  calc
    _ ≤ 20000*(2*L*T)*(freeMeasure D).real (Ioc q b) +
        10000*(2*L*Real.sqrt R*Real.sqrt T) + (abs Z)*cdf D q := h
    _ ≤ L*(T*(cdf D q+40000*(freeMeasure D).real (Ioc q b))+
        20000*Real.sqrt R*Real.sqrt T) := by nlinarith [hZcdf]

private theorem integralSetNormBoundOne {X : Type} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν]
    {B : ℝ} (hB : 0 ≤ B) (hν : ν.real univ ≤ 1) (J : Set X) (F : X → ℝ)
    (hF : ∀ x, ‖F x‖ ≤ B) : ‖∫ x in J, F x ∂ν‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := ν.restrict J) (.of_forall hF)
  rw [measureReal_restrict_apply_univ] at h
  have hJ : ν.real J ≤ 1 := (measureReal_mono (μ := ν) (subset_univ J) (measure_ne_top _ _)).trans hν
  exact (h.trans (mul_le_mul_of_nonneg_left hJ hB)).trans_eq (by rw [mul_one])

private theorem twigLeafChooseNorm {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B : ℝ} (hB : 0 ≤ B) (hm : w.free.real univ ≤ 1) (A : Multiset X)
    (x : X) (q : Level) (F : CompactTree X → ℝ) (hF : ∀ U, ‖F U‖ ≤ B) :
    ‖(.leaf A : CompactTree X).choose w x q F‖ ≤ 2*B := by
  change ‖F (.leaf (x ::ₘ A)) - ∫ r in Ioc q 1,
    F (.branchAt r x (.leaf A)) ∂w.free‖ ≤ 2*B
  have hI := integralSetNormBoundOne w.free hB hm (Ioc q 1)
    (fun r => F (.branchAt r x (.leaf A))) (fun r => hF _)
  calc
    _ ≤ ‖F (.leaf (x ::ₘ A))‖ + ‖∫ r in Ioc q 1,
        F (.branchAt r x (.leaf A)) ∂w.free‖ := norm_sub_le _ _
    _ ≤ B+B := add_le_add (hF _) hI
    _ = 2*B := by ring

private theorem twigForkChooseNorm {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B : ℝ} (hB : 0 ≤ B) (hm : w.free.real univ ≤ 1)
    (hEq : w.left = w.right) (hw : ∀ q, w.right q ∈ Icc (0:ℝ) 1)
    (r lower : Level) (new child : X) (A : Multiset X) (F : CompactTree X → ℝ)
    (hF : ∀ U, ‖F U‖ ≤ B) :
    ‖CompactTree.choose w new lower
      (.fork r (.cons (.leaf A) (.cons (.twig child) .nil))) F‖ ≤ 6*B := by
  have hChild₁ : ‖CompactTree.choose w new r (.leaf A)
      (fun U => F (.fork r (.cons U (.cons (.twig child) .nil))))‖ ≤ 2*B :=
    twigLeafChooseNorm w hB hm A new r (fun U => F (.fork r (.cons U (.cons (.twig child) .nil))))
      (fun _ => hF _)
  have hChild₂ : ‖CompactTree.choose w new r (.twig child)
      (fun U => F (.fork r (.cons (.leaf A) (.cons U .nil))))‖ ≤ 2*B := by
    simpa only [CompactTree.twig] using twigLeafChooseNorm w hB hm (child ::ₘ 0) new r
      (fun U => F (.fork r (.cons (.leaf A) (.cons U .nil)))) (fun _ => hF _)
  have hChildren : ‖CompactTree.chooseChildren w new r
      (.cons (.leaf A) (.cons (.twig child) .nil)) (fun ds => F (.fork r ds))‖ ≤ 4*B := by
    simp only [CompactTree.chooseChildren, add_zero]
    change ‖CompactTree.choose w new r (.leaf A)
        (fun U => F (.fork r (.cons U (.cons (.twig child) .nil))) ) +
      CompactTree.choose w new r (.twig child)
        (fun U => F (.fork r (.cons (.leaf A) (.cons U .nil))))‖ ≤ 4*B
    calc
      _ ≤ ‖CompactTree.choose w new r (.leaf A)
            (fun U => F (.fork r (.cons U (.cons (.twig child) .nil))))‖ +
          ‖CompactTree.choose w new r (.twig child)
            (fun U => F (.fork r (.cons (.leaf A) (.cons U .nil))))‖ := norm_add_le _ _
      _ ≤ 2*B+2*B := add_le_add hChild₁ hChild₂
      _ = 4*B := by ring
  have hCoeff : ‖w.left r-(2:ℝ)*w.right r‖ ≤ 1 := by
    rw [congrFun hEq r]
    rw [show w.right r-(2:ℝ)*w.right r = -w.right r by ring, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (hw r).1]
    exact (hw r).2
  have hEdge := integralSetNormBoundOne w.free hB hm (Ioo lower r)
    (fun s => F (.branchAt s new (.fork r (.cons (.leaf A) (.cons (.twig child) .nil)))))
    (fun s => hF _)
  simp only [CompactTree.choose, CompactForest.length]
  change ‖CompactTree.chooseChildren w new r (.cons (.leaf A) (.cons (.twig child) .nil))
      (fun ds => F (.fork r ds)) +
    (w.left r-(2:ℝ)*w.right r)*F (.fork r (.cons (.twig new) (.cons (.leaf A) (.cons (.twig child) .nil)))) -
      ∫ s in Ioo lower r,
        F (.branchAt s new (.fork r (.cons (.leaf A) (.cons (.twig child) .nil)))) ∂w.free‖ ≤ 6*B
  calc
    _ ≤ ‖CompactTree.chooseChildren w new r (.cons (.leaf A) (.cons (.twig child) .nil))
          (fun ds => F (.fork r ds))‖ +
        ‖(w.left r-(2:ℝ)*w.right r)*F (.fork r (.cons (.twig new) (.cons (.leaf A) (.cons (.twig child) .nil))))‖ +
        ‖∫ s in Ioo lower r,
          F (.branchAt s new (.fork r (.cons (.leaf A) (.cons (.twig child) .nil)))) ∂w.free‖ := by
      calc
        _ ≤ ‖CompactTree.chooseChildren w new r (.cons (.leaf A) (.cons (.twig child) .nil))
              (fun ds => F (.fork r ds)) +
            (w.left r-(2:ℝ)*w.right r)*F (.fork r (.cons (.twig new) (.cons (.leaf A) (.cons (.twig child) .nil))))‖ +
            ‖∫ s in Ioo lower r,
              F (.branchAt s new (.fork r (.cons (.leaf A) (.cons (.twig child) .nil)))) ∂w.free‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 4*B+B+B := by
      refine add_le_add (add_le_add hChildren ?_) hEdge
      rw [norm_mul]
      exact (mul_le_mul hCoeff (hF _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = 6*B := by ring

private theorem twigRunAbsEight {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    {B : ℝ} (hB : 0 ≤ B) (hm : w.free.real univ ≤ 1)
    (hEq : w.left = w.right) (hw : ∀ q, w.right q ∈ Icc (0:ℝ) 1)
    (q : Level) (old x y : X) (F : CompactTree X → ℝ) (hF : ∀ U, ‖F U‖ ≤ B) :
    ‖(CompactTree.twig old).run w q [x,y] F‖ ≤ 8*B := by
  have hLeaf : ‖(.leaf (old ::ₘ 0) : CompactTree X).choose w x q
      (fun (U : CompactTree X) => CompactTree.choose w y q U F)‖ ≤ 8*B := by
    change ‖(fun (U : CompactTree X) => CompactTree.choose w y q U F)
        (.leaf (x ::ₘ old ::ₘ 0)) -
      ∫ r in Ioc q 1,
        (fun (U : CompactTree X) => CompactTree.choose w y q U F)
          (.branchAt r x (.leaf (old ::ₘ 0))) ∂w.free‖ ≤ 8*B
    have hFirst := twigLeafChooseNorm w hB hm (x ::ₘ old ::ₘ 0) y q F hF
    have hEdge := integralSetNormBoundOne w.free (by positivity : 0 ≤ 6*B) hm (Ioc q 1)
      (fun r => CompactTree.choose w y q (.branchAt r x (.leaf (old ::ₘ 0))) F) (fun r => by
        simpa only [CompactTree.branchAt] using
          twigForkChooseNorm w hB hm hEq hw r q y x (old ::ₘ 0) F hF)
    calc
      _ ≤ ‖(.leaf (x ::ₘ old ::ₘ 0) : CompactTree X).choose w y q F‖ +
          ‖∫ r in Ioc q 1,
            CompactTree.choose w y q (.branchAt r x (.leaf (old ::ₘ 0))) F ∂w.free‖ := norm_sub_le _ _
      _ ≤ 2*B+6*B := add_le_add hFirst hEdge
      _ = 8*B := by ring
  change ‖CompactTree.choose w x q (.twig old)
      (fun (U : CompactTree X) => CompactTree.choose w y q U F)‖ ≤ 8*B
  simpa only [CompactTree.twig] using hLeaf

private theorem twigRunCongr {Y : Type} (w : CompactWeights) (q : Level) (old x y : Y)
    (f g : CompactTree Y → ℝ)
    (h : ∀ U : CompactTree Y, U.orderedForks → Sites.Before q U →
      U.labels = old ::ₘ x ::ₘ y ::ₘ 0 → U.size ≤ 5 → f U = g U) :
    (CompactTree.twig old).run w q [x,y] f = (CompactTree.twig old).run w q [x,y] g := by
  let f₁ (U : CompactTree Y) := if U.size ≤ 5 then f U else g U
  have hT : (CompactTree.twig old).size + 2*([x,y] : List Y).length ≤ 5 := by
    simp [CompactTree.twig, CompactTree.size]
  have hL : (↑[x,y] : Multiset Y) + (CompactTree.twig old).labels = old ::ₘ x ::ₘ y ::ₘ 0 := by
    simp [CompactTree.twig, CompactTree.labels]
    rw [add_comm, Multiset.singleton_add]
    rfl
  calc _ = (CompactTree.twig old).run w q [x,y] f₁ :=
        (CompactTree.twig old).run_congr_on_size w q [x,y] f f₁
          (fun U hU => (ite_eq_left (hU.trans hT)).symm)
    _ = _ := (CompactTree.twig old).run_congr_chronology_labels w q [x,y] trivial
        (by simp [Sites.Before, CompactTree.twig]) f₁ g (fun U ho hb hl => by
          unfold f₁
          split_ifs with hs
          · exact h U ho hb (hl.trans hL) hs
          · rfl)

private theorem freeWeightsFacts (D : Trial) (atomless : ∀ q : Level, freeMeasure D {q} = 0) :
    IsFiniteMeasure (CompactWeights.ofFree D.s (freeMeasure D)).free ∧
    (CompactWeights.ofFree D.s (freeMeasure D)).free.real univ ≤ 1 ∧
    (CompactWeights.ofFree D.s (freeMeasure D)).left =
      (CompactWeights.ofFree D.s (freeMeasure D)).right ∧
    ∀ q, (CompactWeights.ofFree D.s (freeMeasure D)).right q ∈ Icc (0:ℝ) 1 := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hMass : D.s+ν.real univ ≤ 1 := (Sites.freeMass D).le
  refine ⟨inferInstanceAs (IsFiniteMeasure ν), ?_, CompactWeights.ofFree_cdf_eq D.s ν atomless,
    CompactWeights.ofFree_cdf_range D.s ν D.floorRange.1.le hMass⟩
  change ν.real univ ≤ 1
  linarith [D.floorRange.1]

private theorem scalarUnit (γ : ℝ) (D : Trial) (q : Level) (keep : X → Bool) (V : Tree) (y : ℝ) :
    |maskedScalarTree γ (imageProfile D) (varianceMap D q) keep
      (V.retimeClocks (varianceMap D)) y| ≤ 1 :=
  (scalarTreeValue_control γ (imageProfile D)
    (selectTreeMarks keep (V.retimeClocks (varianceMap D))) (varianceMap D q)).2 y

private theorem legalOf (f : SKSharp.Long.Exterior.Panel) (u : Choice) (q : Level) (U : Tree)
    (ho : U.orderedForks) (hb : Sites.Before q U)
    (hl : U.labels = SKSharp.Long.Exterior.cName u ::ₘ SKSharp.Long.Exterior.xName f u ::ₘ
      SKSharp.Long.Exterior.yName f u ::ₘ 0) (hs : U.size ≤ 5) :
    SKSharp.Long.Exterior.Legal f u q U := ⟨ho, hb, hs, hl⟩

private theorem validOf (f : SKSharp.Long.Exterior.Panel) (u : Choice) (q : Level) (U : Tree)
    (hb : Sites.Before q U)
    (hl : U.labels = SKSharp.Long.Exterior.cName u ::ₘ SKSharp.Long.Exterior.xName f u ::ₘ
      SKSharp.Long.Exterior.yName f u ::ₘ 0) :
    exteriorValid q (SKSharp.Long.Exterior.cName u) (SKSharp.Long.Exterior.xName f u)
      (SKSharp.Long.Exterior.yName f u) U := by
  have hne := f.ne
  refine ⟨hb, ?_, ?_, ?_⟩ <;> rw [hl] <;>
    simp [SKSharp.Long.Exterior.cName, SKSharp.Long.Exterior.xName,
      SKSharp.Long.Exterior.yName, mark, hne, Ne.symm hne]

private theorem freeIocBound (d : Row) {q b : Level} (hqb : q ≤ b)
    (hb : (b:ℝ) = q + uScale d) (hcq : cdf d.D q ≤ 2*d.v)
    (hu : 0 ≤ uScale d) (hΔ : 0 ≤ d.Δ) :
    (freeMeasure d.D).real (Ioc q b) ≤ 2*d.R^2*(d.v+uScale d+d.Δ) := by
  have hfl : d.D.s ∈ Icc (0:ℝ) 1 := ⟨d.D.floorRange.1.le, d.D.floorRange.2.trans (by norm_num)⟩
  have hI : (freeMeasure d.D).real (Ioc q b) = cdf d.D b - cdf d.D q :=
    QuantitativeFollowup.nativeStreaming_free_real_Ioc d.D.profile.val d.D.s hfl
      d.D.profile.property q b hqb
  have hcb : cdf d.D b ≤ d.R*((b:ℝ)+d.Δ) := (d.moment.2.2 b).1
  have hq : (q:ℝ) ≤ d.R*(cdf d.D q+d.Δ) := (d.moment.2.2 q).2
  have hc0 : 0 ≤ cdf d.D q := Paper.parisiCDF_nonneg _ _
  have hR : 1 ≤ d.R := d.hR
  have hq' : (q:ℝ) ≤ d.R*(2*d.v+d.Δ) :=
    hq.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h1 : cdf d.D b ≤ d.R*(d.R*(2*d.v+d.Δ)+uScale d+d.Δ) := by
    refine hcb.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hb]; linarith
  rw [hI]
  have hRR : d.R ≤ d.R^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hRR hu, mul_le_mul_of_nonneg_right hRR hΔ]

private theorem smallCase (hScalar : LongTwig.TwigScalarStatement) (d : Row) (t : ℝ)
    (hd : SKSharp.Long.Exterior.Data d t) (f : SKSharp.Long.Exterior.Panel) (u : Choice)
    (z : LongList) (hz : SKSharp.Long.Exterior.Good d z) (y : ℝ)
    (hv8 : d.v ≤ 1/(8*d.R)) :
    |SKSharp.Long.Exterior.outerRun d f u z.2 (fun U =>
      SKSharp.Long.Exterior.increment d f u z U * SKSharp.Long.Exterior.scalarArm d f z.2 y U)| ≤
    2*d.H*((8*physicalThermalSquare d.D z.2+2*(4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d)))*
      (2*d.v+80000*d.R^2*(d.v+SKSharp.Long.Exterior.uScale d+d.Δ)) +
      20000*Real.sqrt (4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d))*
        Real.sqrt (8*physicalThermalSquare d.D z.2+2*(4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d)))) := by
  have hN : 2 ≤ d.D.N := by rw [d.size]; have := d.hm; omega
  have hρ : 0 < d.D.ρ := d.ht.1
  have clock := d.geo.clock
  have mass := d.geo.mass
  have atomless : ∀ q : Level, freeMeasure d.D {q} = 0 := fun q => SKSharp.actualFree_atomless clock mass q
  obtain ⟨hM, hv, hH, hu, hΔ, -⟩ := hd.scale.pos
  obtain ⟨-, hvq, hor⟩ := hz.2.2.1.1
  have hvq' : d.v ≤ cdf d.D z.2 := hvq
  have hcq : cdf d.D z.2 ≤ 2*d.v := by
    rcases hor with h | h
    · exact h.le
    · have h1 : 1 < 2*d.v := h.1
      rw [h.2]; linarith
  have hq1 : (z.2:ℝ) ≤ d.R*(cdf d.D z.2 + d.Δ) := (d.moment.2.2 z.2).2
  have haway := hd.scale.away hv8
  have hR := d.hR
  have hq2 : (z.2:ℝ) ≤ d.R*(2*d.v + d.Δ) :=
    hq1.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hqu : (z.2:ℝ) + SKSharp.Long.Exterior.uScale d ≤ 1 := by nlinarith
  let b' : Level := ⟨(z.2:ℝ) + SKSharp.Long.Exterior.uScale d, ⟨by linarith [z.2.property.1], hqu⟩⟩
  have hqb : z.2 < b' := by
    change (z.2:ℝ) < (z.2:ℝ) + SKSharp.Long.Exterior.uScale d
    linarith
  have hSince : SKSharp.Long.Exterior.uScale d ≤ (b':ℝ) - z.2 := by
    change _ ≤ (z.2:ℝ) + SKSharp.Long.Exterior.uScale d - z.2
    linarith
  have hqp : z.2 ≤ z.1 := hz.1.2.1.le
  have hWidth : expectedSelfOverlap d.D z.1 - expectedSelfOverlap d.D z.2 ≤ d.H :=
    (le_abs_self _).trans hz.2.2.2.2.2.1
  have hEq : SKSharp.Long.Exterior.outerRun d f u z.2 (fun U =>
      SKSharp.Long.Exterior.increment d f u z U * SKSharp.Long.Exterior.scalarArm d f z.2 y U) =
      (CompactTree.twig (SKSharp.Long.Exterior.cName u)).run (.ofFree d.D.s (freeMeasure d.D)) z.2
        [SKSharp.Long.Exterior.xName f u, SKSharp.Long.Exterior.yName f u]
        (fun U => sameChildPhysical d.D z.2 z.1 b' (SKSharp.Long.Exterior.cName u)
          (SKSharp.Long.Exterior.xName f u) (SKSharp.Long.Exterior.yName f u)
          (clippedExteriorWeight d.D d.H z.2) U *
          maskedScalarTree (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D) (varianceMap d.D z.2)
            (SKSharp.Long.Exterior.mask f) (U.retimeClocks (varianceMap d.D)) y) := by
    apply twigRunCongr
    intro U _ hb hl _
    have hV := validOf f u z.2 U hb hl
    simp only [SKSharp.Long.Exterior.increment, sameChildPhysical, hV, ↓reduceIte,
      SKSharp.Long.Exterior.scalarArm]
  have hS := (hScalar d.D clock mass f.i f.j f.ne u z.2 y).2
  have hP := sameExteriorChildRawPriceAt d.D hN hρ clock mass atomless (q := z.2) (p := z.1)
    (b := b') (u := SKSharp.Long.Exterior.uScale d) (v := d.v) (H := d.H) hqp hqb hu hv hSince
    hvq' hWidth (SKSharp.Long.Exterior.cName u) (SKSharp.Long.Exterior.xName f u)
    (SKSharp.Long.Exterior.yName f u) (SKSharp.Long.Exterior.mask f) y
    (Real.sqrt (scalarSpeed d.D)) hS (clippedExteriorWeight_measurable d.D d.H z.2)
    (L := 2*d.H) (by positivity) (clippedExteriorWeight_bound d.D hH.le z.2)
  dsimp only at hP
  rw [hEq]
  refine hP.trans ?_
  have hν := freeIocBound d (q := z.2) (b := b') hqb.le rfl hcq hu.le hΔ
  have hX : cdf d.D z.2 + 40000*(freeMeasure d.D).real (Ioc z.2 b') ≤
      2*d.v+80000*d.R^2*(d.v+SKSharp.Long.Exterior.uScale d+d.Δ) := by linarith
  have hT₀ : 0 ≤ physicalThermalSquare d.D z.2 := integral_nonneg fun _ => sq_nonneg _
  have hE₀ : 0 ≤ 4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d) := by positivity
  have hJ : 0 ≤ 8*physicalThermalSquare d.D z.2+2*(4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d)) := by
    positivity
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hX hJ) le_rfl)
    (by positivity)

private theorem largeCase (d : Row) (t : ℝ)
    (hd : SKSharp.Long.Exterior.Data d t) (f : SKSharp.Long.Exterior.Panel) (u : Choice)
    (z : LongList) (hInc : SKSharp.Long.Exterior.IncReduction d f u z) (y : ℝ) :
    |SKSharp.Long.Exterior.outerRun d f u z.2 (fun U =>
      SKSharp.Long.Exterior.increment d f u z U * SKSharp.Long.Exterior.scalarArm d f z.2 y U)| ≤
    64*d.H*physicalThermalSquare d.D z.2 := by
  have atomless : ∀ q : Level, freeMeasure d.D {q} = 0 :=
    fun q => SKSharp.actualFree_atomless d.geo.clock d.geo.mass q
  obtain ⟨hfin, hm, hEqw, hw⟩ := freeWeightsFacts d.D atomless
  obtain ⟨-, -, hH, -⟩ := hd.scale.pos
  have hT₀ : 0 ≤ physicalThermalSquare d.D z.2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ 8*d.H*physicalThermalSquare d.D z.2 := by positivity
  let F' : Tree → ℝ := fun U => if SKSharp.Long.Exterior.Legal f u z.2 U then
    SKSharp.Long.Exterior.increment d f u z U * SKSharp.Long.Exterior.scalarArm d f z.2 y U else 0
  have hEq : SKSharp.Long.Exterior.outerRun d f u z.2 (fun U =>
      SKSharp.Long.Exterior.increment d f u z U * SKSharp.Long.Exterior.scalarArm d f z.2 y U) =
      SKSharp.Long.Exterior.outerRun d f u z.2 F' := by
    apply twigRunCongr
    intro U ho hb hl hs
    exact (ite_eq_left (legalOf f u z.2 U ho hb hl hs)).symm
  have hF' : ∀ U, ‖F' U‖ ≤ 8*d.H*physicalThermalSquare d.D z.2 := by
    intro U
    rw [Real.norm_eq_abs]
    by_cases hL : SKSharp.Long.Exterior.Legal f u z.2 U
    · simp only [F', hL, ↓reduceIte, abs_mul]
      have h1 := (hInc U hL).2
      have h2 := scalarUnit (Real.sqrt (scalarSpeed d.D)) d.D z.2 (SKSharp.Long.Exterior.mask f) U y
      exact (mul_le_mul h1 h2 (abs_nonneg _) hB).trans_eq (mul_one _)
    · simp only [F', hL, ↓reduceIte, abs_zero]
      exact hB
  have h := twigRunAbsEight _ hB hm hEqw hw z.2 (SKSharp.Long.Exterior.cName u)
    (SKSharp.Long.Exterior.xName f u) (SKSharp.Long.Exterior.yName f u) F' hF'
  rw [hEq]
  change ‖(CompactTree.twig (SKSharp.Long.Exterior.cName u)).run _ z.2 _ F'‖ ≤ _ at h
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  ring

public theorem ExteriorTwigField : SKSharp.Long.Exterior.TwigFieldStatement := by
  intro hScalar d t hd f u z hz hInc y
  unfold SKSharp.Long.Exterior.twigCap
  dsimp only
  split_ifs with hv8
  · exact smallCase hScalar d t hd f u z hz y hv8
  · exact largeCase d t hd f u z hInc y

end SKSharp.Long.Proofs
