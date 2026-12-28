module
public import SKUpper.Marked.ScheduledMoveRows
public import SKUpper.Assemblies.III.RouteSingleForkRankVariation
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
public import SKUpper.Assemblies.VI.ReservedSelectedOnStemPieceV1
import all SKUpper.Assemblies.VI.ReservedSelectedOnStemPieceV1
import all SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
public import SKUpper.Assemblies.III.CrossedReuseRanks

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace SKUpper.Route

def FixedRankCoordinateOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  EqOn f id s ∨ ∃ r : ℝ, EqOn f (fun _ => r) s

def FixedRankLevelOn (D : Trial) (s : Set ℝ) (f : ℝ → Level) : Prop :=
  EqOn f (freeQuantile D) s ∨ ∃ q : Level, EqOn f (fun _ => q) s

private def CdfMonomialOn (D : Trial) (s : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ c : ℝ, ∃ e ≤ n, EqOn f (fun w => c * (cdf D (freeQuantile D w))^e) s

private theorem CdfMonomialOn.const {D : Trial} {s : Set ℝ} (c : ℝ) :
    CdfMonomialOn D s (fun _ => c) 0 :=
  ⟨c, 0, le_rfl, fun _ _ => by simp⟩

private theorem CdfMonomialOn.raise {D : Trial} {s : Set ℝ} {f : ℝ → ℝ} {n m : ℕ}
    (hf : CdfMonomialOn D s f n) (h : n ≤ m) : CdfMonomialOn D s f m := by
  obtain ⟨c,e,he,hEq⟩ := hf
  exact ⟨c,e,he.trans h,hEq⟩

private theorem CdfMonomialOn.congr {D : Trial} {s : Set ℝ} {f g : ℝ → ℝ} {n : ℕ}
    (hf : CdfMonomialOn D s f n) (h : EqOn g f s) : CdfMonomialOn D s g n := by
  obtain ⟨c,e,he,hEq⟩ := hf
  exact ⟨c,e,he,h.trans hEq⟩

private theorem CdfMonomialOn.mul {D : Trial} {s : Set ℝ} {f g : ℝ → ℝ} {n m : ℕ}
    (hf : CdfMonomialOn D s f n) (hg : CdfMonomialOn D s g m) :
    CdfMonomialOn D s (fun w => f w * g w) (n+m) := by
  obtain ⟨c,e,he,hEq⟩ := hf
  obtain ⟨d,b,hb,hEg⟩ := hg
  refine ⟨c*d,e+b,add_le_add he hb,?_⟩
  intro w hw
  dsimp only
  rw [hEq hw,hEg hw,pow_add]
  ring

private theorem quantile_of_rankCoordinate {D : Trial} {s : Set ℝ} {f : ℝ → ℝ}
    (h : FixedRankCoordinateOn s f) :
    FixedRankLevelOn D s (fun w => freeQuantile D (f w)) := by
  rcases h with h | ⟨r, h⟩
  · exact Or.inl (fun w hw => congrArg (freeQuantile D) (h hw))
  · exact Or.inr ⟨freeQuantile D r, fun w hw => congrArg (freeQuantile D) (h hw)⟩

private theorem cdf_of_rankLevel {D : Trial} {s : Set ℝ} {f : ℝ → Level}
    (h : FixedRankLevelOn D s f) : CdfMonomialOn D s (fun w => cdf D (f w)) 1 := by
  rcases h with h | ⟨q,h⟩
  · exact ⟨1,1,le_rfl,fun w hw => by dsimp only; rw [h hw, pow_one, one_mul]⟩
  · exact ((CdfMonomialOn.const (D := D) (s := s) (cdf D q)).raise (by decide)).congr
      (fun w hw => congrArg (fun q : Level => cdf D q) (h hw))

private theorem address_coefficient_monomial {D : Trial} {s : Set ℝ} {v k : ℕ}
    (T : ℝ → MarkedSkeleton v k) (a : AddressSlot v) (r : ℝ → ℝ)
    (degree : Fin (v+1) → ℕ)
    (hdegrees : ∀ i, EqOn (fun w => outgoingCount (T w) i) (fun _ => degree i) s)
    (levels : ∀ i, FixedRankLevelOn D s (fun w => (T w).level i))
    (legal : ∀ w ∈ s, legalChoice D (T w) (a.sample (r w))) :
    CdfMonomialOn D s (fun w => addressCoefficient D (T w) (a.sample (r w))) 1 := by
  cases a with
  | structural i =>
    have h := (CdfMonomialOn.const (D := D) (s := s) ((degree i : ℝ)-1)).mul
      (cdf_of_rankLevel (levels i))
    refine h.congr ?_
    intro w hw
    have hwLegal : legalChoice D (T w) (Sum.inl i) := legal w hw
    simp only [addressCoefficient, AddressSlot.sample, ite_eq_left hwLegal, hdegrees i hw]
  | free i =>
    apply ((CdfMonomialOn.const (D := D) (s := s) 1).raise (by decide)).congr
    intro w hw
    have hwLegal : legalChoice D (T w) (Sum.inr (i,r w)) := legal w hw
    simp only [addressCoefficient, AddressSlot.sample]
    exact ite_eq_left hwLegal

private theorem address_level_on {D : Trial} {s : Set ℝ} {v k : ℕ}
    (T : ℝ → MarkedSkeleton v k) (a : AddressSlot v) (r : ℝ → ℝ)
    (levels : ∀ i, FixedRankLevelOn D s (fun w => (T w).level i))
    (rank : FixedRankCoordinateOn s r) :
    FixedRankLevelOn D s (fun w => (choiceAddress D (T w) (a.sample (r w))).2) := by
  cases a with
  | structural i => exact levels i
  | free i => exact quantile_of_rankCoordinate rank

theorem scheduledMoveWeight_monomial_on {D : Trial} {s : Set ℝ} {v k : ℕ}
    (T : ℝ → MarkedSkeleton v k) (u : MoveSlot v k) (r : ℝ → ℝ × ℝ)
    (degree : Fin (v+1) → ℕ)
    (hdegrees : ∀ i, EqOn (fun w => outgoingCount (T w) i) (fun _ => degree i) s)
    (levels : ∀ i, FixedRankLevelOn D s (fun w => (T w).level i))
    (rank₁ : FixedRankCoordinateOn s (fun w => (r w).1))
    (legal : ∀ w ∈ s, legalMove D (T w) (u.sample (r w))) :
    ∃ c : ℝ, ∃ e ≤ 2, EqOn (fun w => (u.sample (r w)).coefficient D (T w))
      (fun w => c * (cdf D (freeQuantile D w))^e) s := by
  change CdfMonomialOn D s _ _
  cases u with
  | oldPair ij => exact (CdfMonomialOn.const 1).raise (by decide)
  | oldFresh i a =>
    have h := address_coefficient_monomial T a (fun w => (r w).1) degree hdegrees levels legal
    exact ((CdfMonomialOn.const (-2)).mul h).raise (by decide)
  | separate a b =>
    have left := address_coefficient_monomial T a (fun w => (r w).1) degree hdegrees levels
      (fun w hw => (legal w hw).1)
    have right := address_coefficient_monomial T b (fun w => (r w).2) degree hdegrees levels
      (fun w hw => (legal w hw).2)
    exact left.mul right
  | same a =>
    have h := address_coefficient_monomial T a (fun w => (r w).1) degree hdegrees levels legal
    exact (cdf_of_rankLevel (address_level_on T a (fun w => (r w).1) levels rank₁)).mul h
  | branch a =>
    have h := address_coefficient_monomial T a (fun w => (r w).1) degree hdegrees levels
      (fun w hw => (legal w hw).1)
    apply (h.raise (by decide)).congr
    intro w hw
    exact ite_eq_left (legal w hw).2

private theorem cdfPaid_mono (D : Trial) : Monotone (fun w => cdf D (freeQuantile D w)) :=
  (Paper.parisiCDF_monotone _).comp
    (QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s)

private theorem cdfPaid_nonneg (D : Trial) (w : ℝ) : 0 ≤ cdf D (freeQuantile D w) :=
  Paper.parisiCDF_nonneg _ _

private theorem eVariation_monomial_bound {D : Trial} {s : Set ℝ} {f : ℝ → ℝ}
    {n : ℕ} (h : CdfMonomialOn D s f n) {A : ℝ}
    (bound : ∀ w ∈ s, |f w| ≤ A) :
    eVariationOn f s ≤ ENNReal.ofReal A := by
  obtain ⟨c,e,_,hEq⟩ := h
  let g := fun w => |f w|
  have hG (w : ℝ) (hw : w ∈ s) :
      g w = |c| * (cdf D (freeQuantile D w))^e := by
    dsimp only [g]
    rw [hEq hw,abs_mul,abs_of_nonneg (pow_nonneg (cdfPaid_nonneg D w) e)]
  have hMono : MonotoneOn g s := by
    intro w hw v hv hwv
    rw [hG w hw, hG v hv]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cdfPaid_nonneg D w) (cdfPaid_mono D hwv) _) (abs_nonneg _)
  have hAbs (w v : ℝ) (hw : w ∈ s) (hv : v ∈ s) (hwv : w ≤ v) :
      |f v - f w| = g v - g w := by
    rw [hEq hv, hEq hw, hG v hv, hG w hw, ← mul_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (cdfPaid_nonneg D w)
        (cdfPaid_mono D hwv) e))]
  unfold eVariationOn
  apply iSup_le
  rintro ⟨m, ⟨u, um, hs⟩⟩
  calc
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal (g (u (j+1)) - g (u j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [edist_dist,Real.dist_eq,hAbs _ _ (hs _) (hs _) (um (Nat.le_succ _))]
    _ = ENNReal.ofReal (g (u m) - g (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        sub_nonneg.mpr (hMono (hs _) (hs _) (um (Nat.le_succ _))))]
      exact congrArg ENNReal.ofReal (Finset.sum_range_sub (g ∘ u) m)
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((sub_le_self _ (abs_nonneg _)).trans (bound _ (hs _)))

private theorem rankVariation_of_zeroExtended {I : Type} {f : I → ℝ → ℝ} {A V : ℝ}
    (hA : 0 ≤ A) (hV : 0 ≤ V) (bound : ∀ x w, |f x w| ≤ A)
    (variation : ∀ x, eVariationOn (f x) univ ≤ ENNReal.ofReal V) :
    RankVariationBound f (A+V) := by
  refine ⟨A,V,hA,hV,le_rfl,bound,?_⟩
  intro x n t ht
  have hv := (eVariationOn.sum_le (f := f x) (n := n) ht (fun _ => mem_univ _)).trans (variation x)
  simp only [edist_dist, Real.dist_eq] at hv
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)] at hv
  exact (ENNReal.ofReal_le_ofReal_iff hV).mp hv

theorem scheduledRow_weight_variation_of_monomial {D : Trial} {I : Type} [MeasurableSpace I]
    {F : ScheduledAppends D I 4} (C : ScheduledRowCell F)
    (x : I) (r v : ℝ → ℝ × ℝ) (s : Set ℝ) (ordered : s.OrdConnected)
    (monomial : ∃ c : ℝ, ∃ e ≤ (4 : ℕ),
      EqOn (fun w => C.coefficient ((x,r w),v w))
        (fun w => c * (cdf D (freeQuantile D w))^e) s) :
    RankVariationBound (fun (_ : Unit) => s.indicator (fun w => C.coefficient ((x,r w),v w))) 2304 := by
  let f := fun w => C.coefficient ((x,r w),v w)
  have hMono : CdfMonomialOn D s f 4 := monomial
  have bound (w : ℝ) : |f w| ≤ 576 :=
    reservedSourceWeightBound ⟨F.base x,F.first x,C.firstMove x (r w),
      F.second x (C.firstMove x (r w)),C.secondMove x (r w) (v w)⟩
  have hv := eVariation_monomial_bound hMono (fun w _ => bound w)
  obtain ⟨hA,hV⟩ := singleForkOrderedCell_indicator_variation ordered f
    (show (0 : ℝ) ≤ 576 by norm_num) (show (0 : ℝ) ≤ 576 by norm_num)
    (fun w _ => bound w) hv
  convert rankVariation_of_zeroExtended (I := Unit) (f := fun _ => s.indicator f)
    (A := 576) (V := 576 + 2*576) (by norm_num) (by norm_num) (fun _ => hA) (fun _ => hV) using 1
  norm_num

theorem scheduledRow_moveWeight_variation {D : Trial} {I : Type} [MeasurableSpace I]
    {F : ScheduledAppends D I 4} (C : ScheduledRowCell F)
    (x : I) (r v : ℝ → ℝ × ℝ) (s : Set ℝ) (ordered : s.OrdConnected)
    (first : ∃ c : ℝ, ∃ e ≤ 2,
      EqOn (fun w => (C.firstMove x (r w)).coefficient D (F.base x).skeleton)
        (fun w => c * (cdf D (freeQuantile D w))^e) s)
    (second : ∃ c : ℝ, ∃ e ≤ 2,
      EqOn (fun w => (C.secondMove x (r w) (v w)).coefficient D
        (C.firstAppend x (r w)).after.skeleton)
        (fun w => c * (cdf D (freeQuantile D w))^e) s) :
    RankVariationBound (fun (_ : Unit) => s.indicator (fun w => C.coefficient ((x,r w),v w))) 2304 := by
  exact scheduledRow_weight_variation_of_monomial C x r v s ordered
    (CdfMonomialOn.mul (D := D) (n := 2) (m := 2) first second)

theorem paidScalarMoment_variation_of_nativeReadout
    {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (D : Trial) (hRow : AdmissibleRow (responseScalarRow D))
    (clock : Monotone (varianceMap D)) (cell : Set ℝ) (moment : ℝ → ℝ)
    (start : Level) (roots : Fin 4 → Level)
    (μ : Measure (S × RowEntrance 1)) [IsProbabilityMeasure μ]
    (side : S → ℝ) (hs : Measurable side) (bs : ∀ s, |side s| ≤ 1)
    (tails : Fin 4 → Kernel (RowEntrance 1) Y) (markov : ∀ i, IsMarkovKernel (tails i))
    (tests : Fin 4 → Y → ℝ) (ht : ∀ i, Measurable (tests i))
    (bt : ∀ i y, |tests i y| ≤ 1)
    (hstart : ∀ w ∈ cell, start ≤ freeQuantile D w)
    (hroots : ∀ w ∈ cell, ∀ i, freeQuantile D w ≤ roots i)
    (readout : ∀ w ∈ cell,
      moment w = scalarProductMoment (scalarSideEntrance D start (freeQuantile D w) μ) side
        (fun i => scalarChildMean D (freeQuantile D w) (roots i) (tails i) (tests i))) :
    eVariationOn moment cell ≤ 6 := by
  let pay := fun q => scalarProductMoment (scalarSideEntrance D start q μ) side
    (fun i => scalarChildMean D q (roots i) (tails i) (tests i))
  have hRead : EqOn moment (pay ∘ freeQuantile D) cell := readout
  rw [eVariationOn.congr hRead]
  refine (eVariationOn.comp_le_of_monotoneOn pay (freeQuantile D)
    ((QuantitativeFollowup.parisiFreeQuantile_monotone D.profile.val D.s).monotoneOn cell)
    (fun _ hw => mem_image_of_mem _ hw)).trans ?_
  exact (nativeScalarProductMoment_variation D hRow clock (freeQuantile D '' cell) start roots
    μ side hs bs tails markov tests ht bt
    (by rintro _ ⟨w,hw,rfl⟩; exact hstart w hw)
    (by rintro _ ⟨w,hw,rfl⟩; exact hroots w hw)).2

private theorem reservedScalarMoment_to_rankCumulant {D : Trial}
    (s : Set ℝ) (M : ℝ → Marked.SourceMoves D 4)
    (bound : ∀ B w, w ∈ s → |scalarPairMoment D (M w).reservedSummand 0 1 B| ≤ 1)
    (var : ∀ B, eVariationOn (fun w => scalarPairMoment D (M w).reservedSummand 0 1 B) s ≤ 6) :
    (∀ w ∈ s, |scalarSourceCumulant D (M w).reservedSummand 0 1| ≤ 6) ∧
    eVariationOn (fun w => scalarSourceCumulant D (M w).reservedSummand 0 1) s ≤ 78 := by
  simpa only [scalarSourceCumulant] using
    scalarCumulant_variation_of_blocks s (fun B w => scalarPairMoment D (M w).reservedSummand 0 1 B)
      bound var

theorem selectedPrefixCoefficient_rankVariation_of_orderedSource
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a false paired key)
    {K : Constants D.β} {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    (core : SelectedPayingBase P.native.slot → Set ℝ)
    (source : SelectedPayingBase P.native.slot → ℝ → Marked.SourceMoves D 4)
    (weight : ∀ x w, w ∈ core x → |responseWeight D x.1| ≤ 2)
    (ordered : ∀ x, (core x).OrdConnected)
    (moves : ∀ x, ∃ c : ℝ, ∃ e ≤ (4 : ℕ), EqOn (fun w => (source x w).coefficient)
        (fun w => c * (cdf D (freeQuantile D w))^e) (core x))
    (momentVariation : ∀ x B, eVariationOn
      (fun w => scalarPairMoment D (source x w).reservedSummand 0 1 B) (core x) ≤ 6)
    (mask : ∀ x, selectedPrefixCoefficientV1 P x = (core x).indicator
      (fun w => key.outside D x.1 (source x w) * (source x w).coefficient)) :
    RankVariationBound (selectedPrefixCoefficientV1 P) (14688 * D.β^4) := by
  let A := 144 * D.β^4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let f := selectedPrefixCoefficientV1 P
  have hSection (x : SelectedPayingBase P.native.slot) :
      (∀ w, |f x w| ≤ A*6) ∧ eVariationOn (f x) univ ≤ ENNReal.ofReal (84*A+2*(A*6)) := by
    let s := core x
    let M := source x
    let c := (if key.tied then (1 : ℝ) else -1) * responseWeight D x.1 * sourcePrefactor D true
    let k := fun w => c * (M w).coefficient
    let κ := fun w => scalarSourceCumulant D (M w).reservedSummand 0 1
    have hMono : CdfMonomialOn D s k 4 := by
      have h : CdfMonomialOn D s (fun w => (M w).coefficient) 4 := moves x
      exact (CdfMonomialOn.const (D := D) (s := s) c).mul h
    have hWeight (w : ℝ) (hw : w ∈ s) : |k w| ≤ A := by
      have hc : |c| ≤ D.β^4/4 := by
        have hsign : |(if key.tied then (1:ℝ) else -1)| = 1 := by cases key.tied <;> norm_num
        have hPref := reservedPrefactorBound D
        simp only [c,abs_mul,hsign,one_mul,abs_of_nonneg hPref.1]
        calc
          _ ≤ 2 * (D.β^4/8) :=
            mul_le_mul (weight x w hw) hPref.2 hPref.1 (by norm_num)
          _ = _ := by ring
      rw [show |k w| = |c| * |(M w).coefficient| from abs_mul _ _]
      exact (mul_le_mul hc (reservedSourceWeightBound (M w)) (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp [A]; ring)
    have hVar := eVariation_monomial_bound hMono hWeight
    have momentBound (B : Finset (Fin 3)) (w : ℝ) :
        |scalarPairMoment D (M w).reservedSummand 0 1 B| ≤ 1 :=
      reservedScalarMoment_le_one _ _ _ B
        (reservedScalarProbability Marked.normalizedRowLawsV3.1 test _)
    obtain ⟨hScalar,hScalarVar⟩ := reservedScalarMoment_to_rankCumulant s M
      (fun B w _ => momentBound B w) (momentVariation x)
    have hAmp (w : ℝ) (hw : w ∈ s) : |k w * κ w| ≤ A*6 := by
      rw [abs_mul]
      exact mul_le_mul (hWeight w hw) (hScalar w hw) (abs_nonneg _) hA
    have hVarProd : eVariationOn (fun w => k w * κ w) s ≤ ENNReal.ofReal (84*A) := by
      have hn₁ (w : ℝ) (hw : w ∈ s) : ‖k w‖ₑ ≤ ENNReal.ofReal A := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hWeight w hw)
      have hn₂ (w : ℝ) (hw : w ∈ s) : ‖κ w‖ₑ ≤ 6 := by
        rw [Real.enorm_eq_ofReal_abs, ← (show ENNReal.ofReal (6:ℝ) = 6 by norm_num)]
        exact ENNReal.ofReal_le_ofReal (hScalar w hw)
      refine (eVariationOn_fun_mul_le hn₁ hn₂).trans ?_
      calc
        _ ≤ ENNReal.ofReal A * 78 + 6 * ENNReal.ofReal A := by gcongr
        _ = _ := by
          rw [show (84:ℝ)*A = A*78+6*A by ring,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
          norm_num
    have hf : f x = s.indicator (fun w => k w * κ w) := by
      change selectedPrefixCoefficientV1 P x = _
      rw [mask x]
      congr 1
      funext w
      rw [ReservedSourceKeyV2.outside]
      dsimp only [k, κ, c, M]
      ring
    rw [hf]
    exact singleForkOrderedCell_indicator_variation (ordered x) _
      (by positivity) (by positivity) hAmp hVarProd
  have hResult := rankVariation_of_zeroExtended (f := f) (A := A*6) (V := 84*A+2*(A*6))
    (by positivity) (by positivity) (fun x => (hSection x).1) (fun x => (hSection x).2)
  change RankVariationBound f _
  convert hResult using 1
  dsimp only [A]
  ring

theorem selectedPrefixCoefficient_eq_orderedSource_of_zero
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a false paired key)
    (core : SelectedPayingBase P.native.slot → Set ℝ)
    (source : SelectedPayingBase P.native.slot → ℝ → Marked.SourceMoves D 4)
    (included : ∀ x w,
      (x,w) ∈ selectedPayingOrderPiece P.native.slot D.s P.native.occupied → w ∈ core x)
    (agrees : ∀ x w, (x,w) ∈ selectedPayingOrderPiece P.native.slot D.s P.native.occupied →
      source x w = P.native.source (selectedPayingJoin P.native.slot (x,w)))
    (zero : ∀ x w, w ∈ core x →
      (x,w) ∉ selectedPayingOrderPiece P.native.slot D.s P.native.occupied →
      key.outside D x.1 (source x w) * (source x w).coefficient = 0) :
    ∀ x, selectedPrefixCoefficientV1 P x = (core x).indicator
      (fun w => key.outside D x.1 (source x w) * (source x w).coefficient) := by
  intro x
  funext w
  unfold selectedPrefixCoefficientV1
  by_cases hw : (x,w) ∈ selectedPayingOrderPiece P.native.slot D.s P.native.occupied
  · let y := selectedPayingJoin P.native.slot (x,w)
    have hNative : y ∈ P.native.occupied ∧ w ∈ Ioo 0 (1-D.s) := hw
    rw [ite_eq_left hw, indicator_of_mem (included x w hw), agrees x w hw]
    change P.native.outside y * (P.native.source y).coefficient =
      key.outside D x.1 (P.native.source y) * (P.native.source y).coefficient
    rw [P.outside_eq y hNative.1, show y.1 = x.1 from selectedPayingJoin_exterior _ (x,w)]
  · rw [ite_eq_right hw]
    by_cases hCore : w ∈ core x
    · rw [indicator_of_mem hCore, zero x w hCore hw]
    · rw [indicator_of_notMem hCore]

end SKUpper.Route
