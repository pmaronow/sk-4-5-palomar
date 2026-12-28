module
public import SKUpper.Statements.III.TaggedCumulantSumsParts
public import SKUpper.Statements.III.TaggedCumulantAlgebra
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Restarts
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Statements.III.TaggedTransportV2
import SKUpper.Marked.GenealogyAttach
import SKUpper.Marked.GenealogyRanks

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical NNReal

namespace SKUpper
open FourPapersCommon QuantitativePaper

namespace TaggedDisconnectedV3

private def lowerAnchor (S : Set ℝ) (x : ℝ) : ℝ := sSup (S ∩ Iic x)

private def upperAnchor (S : Set ℝ) (x : ℝ) : ℝ := sInf (S ∩ Ici x)

private theorem anchorCuts {S : Set ℝ} (hS : IsCompact S) (h₀ : (0 : ℝ) ∈ S) (h₁ : (1 : ℝ) ∈ S)
    (x : Level) : IsGreatest (S ∩ Iic (x : ℝ)) (lowerAnchor S x) ∧
      IsLeast (S ∩ Ici (x : ℝ)) (upperAnchor S x) :=
  ⟨(hS.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, x.property.1⟩,
    (hS.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, x.property.2⟩⟩

private def interpolate (S : Set ℝ) (f : ℝ → ℝ) (x : Level) : ℝ :=
  let l := lowerAnchor S x
  let r := upperAnchor S x
  f l + ((x : ℝ) - l) / (r - l) * (f r - f l)

private theorem interpolate_bounds {S : Set ℝ} (hS : IsCompact S) (h₀ : (0 : ℝ) ∈ S)
    (h₁ : (1 : ℝ) ∈ S) {f : ℝ → ℝ} (hf : MonotoneOn f S) (x : Level) :
    f (lowerAnchor S x) ≤ interpolate S f x ∧ interpolate S f x ≤ f (upperAnchor S x) := by
  obtain ⟨hl, hr⟩ := anchorCuts hS h₀ h₁ x
  let l := lowerAnchor S x
  let r := upperAnchor S x
  have hxl : l ≤ (x : ℝ) := hl.1.2
  have hxr : (x : ℝ) ≤ r := hr.1.2
  have hlr : l ≤ r := hxl.trans hxr
  have hF : 0 ≤ f r - f l := sub_nonneg.mpr (hf hl.1.1 hr.1.1 hlr)
  have hfrac : ((x : ℝ) - l) / (r - l) ≤ 1 := by
    rcases hlr.lt_or_eq with hlt | he
    · exact (div_le_one (sub_pos.mpr hlt)).2 (sub_le_sub_right hxr _)
    · simp [he]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hlr)) hF)
  · have hprod := mul_le_mul_of_nonneg_right hfrac hF
    change f l + ((x : ℝ) - l) / (r - l) * (f r - f l) ≤ f r
    linarith

private theorem interpolate_monotone {S : Set ℝ} (hS : IsCompact S) (h₀ : (0 : ℝ) ∈ S)
    (h₁ : (1 : ℝ) ∈ S) {f : ℝ → ℝ} (hf : MonotoneOn f S) : Monotone (interpolate S f) := by
  intro x y hxy
  obtain ⟨hlx, hrx⟩ := anchorCuts hS h₀ h₁ x
  obtain ⟨hly, hry⟩ := anchorCuts hS h₀ h₁ y
  by_cases hz : ∃ z ∈ S, (x : ℝ) ≤ z ∧ z ≤ (y : ℝ)
  · obtain ⟨z, hzS, hxz, hzy⟩ := hz
    have hlr := (hrx.2 ⟨hzS, hxz⟩).trans (hly.2 ⟨hzS, hzy⟩)
    exact (interpolate_bounds hS h₀ h₁ hf x).2.trans
      ((hf hrx.1.1 hly.1.1 hlr).trans (interpolate_bounds hS h₀ h₁ hf y).1)
  · have hxy' : (x : ℝ) ≤ (y : ℝ) := hxy
    have hl : lowerAnchor S x = lowerAnchor S y :=
      le_antisymm (hly.2 ⟨hlx.1.1, hlx.1.2.trans hxy'⟩)
        (hlx.2 ⟨hly.1.1, le_of_not_ge (fun h => hz ⟨_, hly.1.1, h, hly.1.2⟩)⟩)
    have hr : upperAnchor S x = upperAnchor S y :=
      le_antisymm (hrx.2 ⟨hry.1.1, hxy'.trans hry.1.2⟩)
        (hry.2 ⟨hrx.1.1, le_of_not_ge (fun h => hz ⟨_, hrx.1.1, hrx.1.2, h⟩)⟩)
    let l := lowerAnchor S x
    let r := upperAnchor S x
    have hlr : l ≤ r := hlx.1.2.trans hrx.1.2
    have hF : 0 ≤ f r - f l := sub_nonneg.mpr (hf hlx.1.1 hrx.1.1 hlr)
    unfold interpolate
    rw [← hl, ← hr]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy' _) (sub_nonneg.mpr hlr)) hF)

private theorem extendedMean_eq_interpolate (D : Trial) (hS : IsCompact (clockAnchors D))
    (x : Level) : extendedMean D x = interpolate (clockAnchors D) (anchorMean D) x := by
  by_cases hx : (x : ℝ) ∈ clockAnchors D
  · simp only [extendedMean, hx, ite_true]
    have h₀ : (0 : ℝ) ∈ clockAnchors D := by simp [clockAnchors]
    have h₁ : (1 : ℝ) ∈ clockAnchors D := by simp [clockAnchors]
    have hl : lowerAnchor (clockAnchors D) x = (x : ℝ) :=
      le_antisymm (anchorCuts hS h₀ h₁ x).1.1.2 ((anchorCuts hS h₀ h₁ x).1.2 ⟨hx, le_rfl⟩)
    simp [interpolate, hl]
  · simp only [extendedMean, hx, ite_false, interpolate, lowerAnchor, upperAnchor]

private theorem incidentVariance_nonnegative (D : Trial) : 0 ≤ incidentVariance D := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  unfold incidentVariance oldTime
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
    (sub_nonneg.mpr hN)) (by positivity)

private theorem varianceMap_order (D : Trial) (hρ : 0 < D.ρ) :
    StrictMono (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 := by
  let S := clockAnchors D
  have hS : IsCompact S := by
    have hc : IsCompact (freeSupport D) :=
      isCompact_univ.of_isClosed_subset Measure.isClosed_support (Set.subset_univ _)
    exact (hc.image continuous_subtype_val).union (Set.toFinite _).isCompact
  have h₀ : (0 : ℝ) ∈ S := by simp [S, clockAnchors]
  have h₁ : (1 : ℝ) ∈ S := by simp [S, clockAnchors]
  have bounds (x : ℝ) : anchorMean D x ∈ Icc (0 : ℝ) 1 := by
    unfold anchorMean
    split_ifs <;> first | (norm_num; done) | exact QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one _ _ _ _ _ _
  have hm : Monotone (expectedSelfOverlap D) := QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val
    D.β (oldTime D) D.s D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hSBounds : S ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · rcases (show x = 0 ∨ x = 1 by simpa using hx) with rfl | rfl <;> norm_num
  have ha : MonotoneOn (anchorMean D) S := by
    intro x hx y hy hxy
    by_cases hx₀ : x = 0
    · simpa [hx₀, anchorMean] using (bounds y).1
    by_cases hy₁ : y = 1
    · simpa [hy₁, anchorMean] using (bounds x).2
    have hx₁ : x ≠ 1 := fun e => hy₁ (le_antisymm (hSBounds hy).2 (e ▸ hxy))
    have hy₀ : y ≠ 0 := fun e => hx₀ (le_antisymm (e ▸ hxy) (hSBounds hx).1)
    simp only [anchorMean, hx₀, hx₁, hy₀, hy₁, ite_false]
    apply hm
    rw [projIcc_of_mem _ (hSBounds hx), projIcc_of_mem _ (hSBounds hy)]
    exact hxy
  have he : Monotone (extendedMean D) := by
    intro x y h
    rw [extendedMean_eq_interpolate D hS, extendedMean_eq_interpolate D hS]
    exact interpolate_monotone hS h₀ h₁ ha h
  have he₀ : extendedMean D 0 = 0 := by simp [extendedMean, clockAnchors, anchorMean]
  have he₁ : extendedMean D 1 = 1 := by simp [extendedMean, clockAnchors, anchorMean]
  have hc : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hi := incidentVariance_nonnegative D
  have hd : 0 < scalarSpeed D := add_pos_of_pos_of_nonneg hc hi
  let f := fun q : Level =>
    (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D
  have hzero : f 0 = 0 := by simp [f, he₀]
  have hone : f 1 = 1 := by
    have hne : fieldSpeed D.β D.ρ + incidentVariance D ≠ 0 := hd.ne'
    simp [f, he₁, scalarSpeed, hne]
  have hf : StrictMono f := fun x y hxy => (div_lt_div_iff_of_pos_right hd).2
    (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy hc) (mul_le_mul_of_nonneg_left (he hxy.le) hi))
  have hv (q : Level) : (varianceMap D q : ℝ) = f q := by
    have hq : f q ∈ Icc (0 : ℝ) 1 :=
      ⟨hzero ▸ hf.monotone (show (0 : Level) ≤ q from q.property.1),
        hone ▸ hf.monotone (show q ≤ (1 : Level) from q.property.2)⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hq)
  refine ⟨fun x y h => ?_, Subtype.ext ((hv 0).trans hzero), Subtype.ext ((hv 1).trans hone)⟩
  change (varianceMap D x : ℝ) < (varianceMap D y : ℝ)
  rw [hv, hv]
  exact hf h

private theorem exists_orderIso_on_finset (f : Level → Level) (hf : StrictMono f)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (S : Finset Level) :
    ∃ e : Level ≃o Level, ∀ x ∈ S, e x = f x := by
  let T := insert 0 (insert 1 S)
  have h₀ : 0 ∈ T := Finset.mem_insert_self ..
  have h₁ : 1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hT : T.Nonempty := ⟨0, h₀⟩
  let P := (T ×ˢ T).filter fun z => z.1 < z.2
  have memP {x y : Level} (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y) : (x, y) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  have hP : P.Nonempty := ⟨(0, 1), memP h₀ h₁ (show (0 : ℝ) < 1 by norm_num)⟩
  let slope := fun z : Level × Level => ((f z.2 : ℝ) - f z.1) / ((z.2 : ℝ) - z.1)
  let l := P.inf' hP slope
  let r := P.sup' hP slope
  have hl : 0 < l := by
    apply (Finset.lt_inf'_iff hP).2
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    exact div_pos (sub_pos.mpr (hf h)) (sub_pos.mpr h)
  have hr : 0 < r := by
    obtain ⟨z, hz⟩ := hP
    exact hl.trans_le ((Finset.inf'_le slope hz).trans (Finset.le_sup' slope hz))
  let G := fun (a : Level) (x : ℝ) => (f a : ℝ) + max (l * (x - a)) (r * (x - a))
  let F := fun x : ℝ => T.inf' hT (fun a => G a x)
  have hG (a : Level) : StrictMono (G a) := by
    intro x y hxy
    apply add_lt_add_of_le_of_lt le_rfl
    exact max_lt_iff.mpr
      ⟨(mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hl).trans_le (le_max_left _ _),
        (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hr).trans_le (le_max_right _ _)⟩
  have hF : StrictMono F := by
    intro x y hxy
    apply (Finset.lt_inf'_iff hT).2
    intro a ha
    exact (Finset.inf'_le (fun b => G b x) ha).trans_lt (hG a hxy)
  have hFc : Continuous F := by
    apply Continuous.finset_inf'_apply hT
    intro a _
    dsimp only [G]
    fun_prop
  have hval (x : Level) (hx : x ∈ T) : F x = f x := by
    apply le_antisymm
    · exact (Finset.inf'_le (fun a => G a x) hx).trans_eq (by simp [G])
    · apply Finset.le_inf' hT
      intro a ha
      rcases lt_trichotomy a x with h | rfl | h
      · have hs := Finset.le_sup' slope (memP ha hx h)
        have hle := (div_le_iff₀ (sub_pos.mpr h : 0 < (x : ℝ) - a)).mp hs
        exact (sub_le_iff_le_add'.mp hle).trans (add_le_add le_rfl (le_max_right _ _))
      · simp [G]
      · have hs := Finset.inf'_le slope (memP hx ha h)
        have hle := (le_div_iff₀ (sub_pos.mpr h : 0 < (a : ℝ) - x)).mp hs
        have hle' : (f x : ℝ) ≤ (f a : ℝ) + l * ((x : ℝ) - a) := by linarith
        exact hle'.trans (add_le_add le_rfl (le_max_left _ _))
  have hF₀ : F 0 = 0 := by simpa [hf₀] using hval 0 h₀
  have hF₁ : F 1 = 1 := by simpa [hf₁] using hval 1 h₁
  let ψ : Level → Level := fun x => ⟨F x, ⟨hF₀ ▸ hF.monotone x.property.1,
    hF₁ ▸ hF.monotone x.property.2⟩⟩
  have hψ : StrictMono ψ := fun _ _ h => hF h
  have hsurj : Function.Surjective ψ := by
    intro x
    have hs := hFc.continuousOn.surjOn_Icc (s := Icc (0 : ℝ) 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [hF₀, hF₁] at hs
    obtain ⟨y, hy, he⟩ := hs x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  let e : Level ≃o Level := { Equiv.ofBijective ψ ⟨hψ.injective, hsurj⟩ with
    map_rel_iff' := hψ.le_iff_le }
  exact ⟨e, fun x hx => Subtype.ext (hval x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))⟩

private theorem clockZero (φ : Level ≃o Level) : φ 0 = 0 := by
  obtain ⟨x, hx⟩ := φ.surjective 0
  have hz : φ 0 ≤ φ x := φ.monotone (show (0 : Level) ≤ x from x.property.1)
  rw [hx] at hz
  exact le_antisymm hz (φ 0).property.1

private theorem clockOne (φ : Level ≃o Level) : φ 1 = 1 := by
  obtain ⟨x, hx⟩ := φ.surjective 1
  have ho : φ x ≤ φ 1 := φ.monotone (show x ≤ (1 : Level) from x.property.2)
  rw [hx] at ho
  exact le_antisymm (φ 1).property.2 ho

private abbrev mapAddress {v : ℕ} (φ : Level ≃o Level) (a : TreeAddress v) : TreeAddress v :=
  (a.1, φ a.2)

private theorem mapAddress_injective {v : ℕ} (φ : Level ≃o Level) :
    Function.Injective (mapAddress (v := v) φ) := by
  intro a b h
  have h₁ := congrArg (fun z : TreeAddress v => z.1) h
  have h₂ := congrArg (fun z : TreeAddress v => z.2) h
  exact Prod.ext h₁ (φ.injective h₂)

private abbrev retimedSkeleton {v k : ℕ} (φ : Level ≃o Level) (T : MarkedSkeleton v k) :
    MarkedSkeleton v k where
  level := φ ∘ T.level
  parent := T.parent
  terminal := T.terminal
  rootLevel := (congrArg φ T.rootLevel).trans (clockZero φ)
  rootParent := T.rootParent
  parentEarlier i hi := ⟨(T.parentEarlier i hi).1, φ.strictMono (T.parentEarlier i hi).2⟩
  ends a := (congrArg φ (T.ends a)).trans (clockOne φ)
  continues i hi := T.continues i (φ.lt_iff_lt.mp ((clockOne φ).symm ▸ hi))
  occupied i hi := T.occupied i (φ.injective (hi.trans (clockOne φ).symm))

private theorem retimed_legalAddress {v k : ℕ} (φ : Level ≃o Level) (T : MarkedSkeleton v k)
    (a : TreeAddress v) : legalAddress (retimedSkeleton φ T) (mapAddress φ a) ↔ legalAddress T a := by
  change (φ a.2 = φ (T.level a.1) ∨
    φ (T.level (T.parent a.1)) < φ a.2 ∧ φ a.2 < φ (T.level a.1)) ↔ _
  simp only [φ.injective.eq_iff, φ.lt_iff_lt, legalAddress, mem_Ioo]

private theorem retimed_ancestry {v k : ℕ} (φ : Level ≃o Level) (T : MarkedSkeleton v k)
    (a b : Fin (v + 1)) : onAncestry (retimedSkeleton φ T) a b ↔ onAncestry T a b := by
  have eq (n : ℕ) : ascend (retimedSkeleton φ T) b n = ascend T b n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg T.parent ih
  simp only [onAncestry, eq]

private theorem retimed_addressMeet {v k : ℕ} (φ : Level ≃o Level) (T : MarkedSkeleton v k)
    (a b : TreeAddress v) :
    addressMeet (retimedSkeleton φ T) (mapAddress φ a) (mapAddress φ b) =
      φ (addressMeet T a b) := by
  simp only [addressMeet, retimed_ancestry, Function.comp_apply]
  split_ifs with h₁ h₂ h₃
  · rcases le_total a.2 b.2 with h | h
    · rw [min_eq_left h, min_eq_left (φ.monotone h)]
    · rw [min_eq_right h, min_eq_right (φ.monotone h)]
  · rfl
  · rfl
  let S := {i : Fin (v + 1) | onAncestry T i a.1 ∧ onAncestry T i b.1}
  have root (i : Fin (v + 1)) : onAncestry T 0 i :=
    ⟨v, le_rfl, T.ascend_eq_root i v (Nat.lt_succ_iff.mp i.isLt)⟩
  have hS : S.Nonempty := ⟨0, root a.1, root b.1⟩
  let l := fun i => (T.level i : ℝ)
  have hmax := ((Set.toFinite S).image l).isCompact.isGreatest_sSup (hS.image l)
  obtain ⟨q, hq, hval⟩ := hmax.1
  have hle (i : Fin (v + 1)) (hi : i ∈ S) : T.level i ≤ T.level q :=
    (hmax.2 (mem_image_of_mem l hi)).trans_eq hval.symm
  have hmax' (e : Level ≃o Level) :
      IsGreatest {r : ℝ | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧
        r = (e (T.level i) : ℝ)} (e (T.level q) : ℝ) := by
    refine ⟨⟨q, hq.1, hq.2, rfl⟩, ?_⟩
    rintro r ⟨i, ha, hb, rfl⟩
    exact e.monotone (hle i ⟨ha, hb⟩)
  have hmaxId : IsGreatest {r : ℝ | ∃ i, onAncestry T i a.1 ∧ onAncestry T i b.1 ∧
      r = (T.level i : ℝ)} (T.level q : ℝ) := hmax' (OrderIso.refl Level)
  rw [(hmax' φ).csSup_eq, hmaxId.csSup_eq]
  rw [projIcc_of_mem _ (φ (T.level q)).property, projIcc_of_mem _ (T.level q).property]

private abbrev retimedOriginal {k : ℕ} (φ : Level ≃o Level) (G : OriginalTree k) : OriginalTree k :=
  { G with
    level := φ ∘ G.level
    schedule := ⟨φ.monotone.comp_antitone G.schedule.1,
      (congrArg φ G.schedule.2.1).trans (clockOne φ),
      (congrArg φ G.schedule.2.2).trans (clockZero φ)⟩ }

private def retimedContraction {v k : ℕ} (φ : Level ≃o Level)
    {T : MarkedSkeleton v k} {G : OriginalTree k} (C : FieldContraction T G) :
    FieldContraction (retimedSkeleton φ T) (retimedOriginal φ G) where
  point := mapAddress φ ∘ C.point
  root := by simp only [Function.comp_apply, C.root, mapAddress, clockZero]
  location p j hp := ⟨(retimed_legalAddress φ T _).2 (C.location p j hp).1,
    congrArg φ (C.location p j hp).2⟩
  onto i := by
    obtain ⟨p, j, hp, he⟩ := C.onto i
    exact ⟨p, j, hp, congrArg (mapAddress φ) he⟩
  edge p step j j' hp hp' := by
    have h := C.edge p step j j' hp hp'
    change (if φ (G.level j) = φ (G.level j') then
      mapAddress φ (C.point (p ++ [step])) = mapAddress φ (C.point p)
      else samePositiveSegment (retimedSkeleton φ T) (mapAddress φ (C.point p))
        (mapAddress φ (C.point (p ++ [step]))))
    by_cases he : G.level j = G.level j'
    · rw [ite_eq_left (congrArg φ he)]
      rw [ite_eq_left he] at h
      exact congrArg (mapAddress φ) h
    · rw [ite_eq_right (fun e => he (φ.injective e))]
      rw [ite_eq_right he] at h
      obtain ⟨hlt, hpar⟩ := h
      refine ⟨φ.strictMono hlt, hpar.imp_right ?_⟩
      rintro ⟨ht, hn, heq⟩
      exact ⟨congrArg φ ht, hn, heq⟩
  zeroOnly p p' j j' hp hp' he := by
    obtain ⟨c, a, b, d, ha, hb, hc, hj, hj'⟩ := C.zeroOnly p p' j j' hp hp'
      (mapAddress_injective φ he)
    exact ⟨c, a, b, d, ha, hb, hc, congrArg φ hj, congrArg φ hj'⟩
  terminals i := by
    change mapAddress φ (C.point (terminalNode G.tree (G.labels i))) = (T.terminal i, 1)
    rw [C.terminals]
    exact Prod.ext rfl (clockOne φ)

private abbrev retimedHistory {k : ℕ} (φ : Level ≃o Level) (H : HistoryTree k) : HistoryTree k :=
  { H with
    skeleton := retimedSkeleton φ H.skeleton
    original := retimedOriginal φ H.original
    contraction := retimedContraction φ H.contraction }

private abbrev retimedKeepsHistory {k l : ℕ} (φ : Level ≃o Level) {H : HistoryTree k}
    {J : HistoryTree l} (K : KeepsHistory H J) :
    KeepsHistory (retimedHistory φ H) (retimedHistory φ J) where
  spin := K.spin
  spin_injective := K.spin_injective
  vertex := K.vertex
  vertex_key := K.vertex_key
  point := mapAddress φ ∘ K.point ∘ mapAddress φ.symm
  point_injective a b ha hb he := by
    apply mapAddress_injective φ.symm
    apply K.point_injective _ _
    · exact (retimed_legalAddress φ H.skeleton _).1 (by simpa [mapAddress] using ha)
    · exact (retimed_legalAddress φ H.skeleton _).1 (by simpa [mapAddress] using hb)
    · exact mapAddress_injective φ he
  keep_vertex i := by
    change mapAddress φ (K.point (i, φ.symm (φ (H.skeleton.level i)))) = _
    rw [φ.symm_apply_apply, K.keep_vertex]
    rfl
  same_time a ha := by
    have h := (retimed_legalAddress φ H.skeleton (mapAddress φ.symm a)).1
      (by simpa [mapAddress] using ha)
    change φ (K.point (mapAddress φ.symm a)).2 = a.2
    rw [K.same_time _ h]
    exact φ.apply_symm_apply a.2
  legality a ha := by
    have h := (retimed_legalAddress φ H.skeleton (mapAddress φ.symm a)).1
      (by simpa [mapAddress] using ha)
    exact (retimed_legalAddress φ J.skeleton _).2 (K.legality _ h)
  ancestry a b ha hb := by
    have ha' := (retimed_legalAddress φ H.skeleton (mapAddress φ.symm a)).1
      (by simpa [mapAddress] using ha)
    have hb' := (retimed_legalAddress φ H.skeleton (mapAddress φ.symm b)).1
      (by simpa [mapAddress] using hb)
    change addressMeet (retimedSkeleton φ J.skeleton) (mapAddress φ (K.point _))
      (mapAddress φ (K.point _)) = _
    rw [retimed_addressMeet, K.ancestry _ _ ha' hb', ← retimed_addressMeet]
    simp [mapAddress, retimedHistory]
  terminals := K.terminals

private abbrev retimedAppend {k : ℕ} (φ : Level ≃o Level) {H : HistoryTree k}
    (A : AddressedAppend H) : AddressedAppend (retimedHistory φ H) where
  arity := A.arity
  after := retimedHistory φ A.after
  keep := retimedKeepsHistory φ A.keep
  first := A.first
  second := A.second
  distinct := A.distinct
  exhaustive := A.exhaustive

private theorem responseScalarRow_admissible (D : Trial) (hρ : 0 < D.ρ) :
    AdmissibleRow (responseScalarRow D) := by
  obtain ⟨hφ, h₀, _⟩ := varianceMap_order D hρ
  have hSpeed : 0 ≤ scalarSpeed D := by
    exact add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (incidentVariance_nonnegative D)
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, ?_, fun _ => le_rfl, fun _ => ?_⟩
  · change imageProfile D ∈ scalarFloor D.s
    unfold imageProfile
    change ENNReal.ofReal D.s ≤ (D.profile.val.map (varianceMap D) : Measure Level) {zeroOverlap}
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hφ.monotone.measurable (measurableSet_singleton _)]
    exact D.profile.property.trans (measure_mono (by
      rintro x hx
      rw [mem_singleton_iff.mp hx]
      exact h₀))
  · change scalarSpeed D * (0 : ℝ) = 0 ∧ Monotone (fun q : Level => scalarSpeed D * (q : ℝ)) ∧
      ∃ C : ℝ≥0, LipschitzWith C (fun q : Level => scalarSpeed D * (q : ℝ))
    refine ⟨mul_zero _, fun _ _ h => mul_le_mul_of_nonneg_left h hSpeed, ?_⟩
    have lin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp lin⟩

private def scalarSpinIntegral (D : Trial) {k : ℕ} (G : OriginalTree k)
    (F : (Fin k → Configuration 1) → ℝ) : ℝ :=
  ∫ z, F (fun i => spinAt (E := VectorBrownianSample 1) (G.labels i) z.2)
    ∂rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree

private theorem treeContinuation_eq_on_levels {m j : ℕ} (R : CascadeRow m) (g : Couplings m)
    (p q : ℕ → Level) (T : FiniteTerminalGenealogy j) (h : ∀ d ≤ j, p d = q d)
    (x : Fin m → ℝ) : treeContinuation R g p T x = treeContinuation R g q T x := by
  induction T generalizing x with
  | leaf => rfl
  | fork S T ihS ihT => rw [treeContinuation, treeContinuation, ihS h, ihT h]
  | @advance d T ih =>
    simp only [treeContinuation, h d (Nat.le_succ d), h (d + 1) le_rfl,
      ih (fun i hi => h i (hi.trans (Nat.le_succ d)))]

private theorem rawLaw_eq_on_levels {m j : ℕ} (R : CascadeRow m)
    (p q : ℕ → Level) (T : FiniteTerminalGenealogy j) (h : ∀ d ≤ j, p d = q d) :
    rawLaw R p T = rawLaw R q T := by
  unfold rawLaw
  simp only [treeContinuation_eq_on_levels R _ p q T h]

private theorem scalarSpinIntegral_observed (D : Trial) {k : ℕ} (G : OriginalTree k)
    (φ : Level ≃o Level) (hφ : ∀ d ≤ G.depth, varianceMap D (G.level d) = φ (G.level d))
    (F : (Fin k → Configuration 1) → ℝ) :
    scalarSpinIntegral D G F =
      ∫ y, F y.2.1 ∂observedTreeLaw (responseScalarRow D) (retimedOriginal φ G)
        (Fin.elim0 : Fin 0 → Fin k) Fin.elim0 := by
  let R := responseScalarRow D
  let J := retimedOriginal φ G
  let sample := fun z : Couplings 1 ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample 1) (Configuration 1) J.tree =>
    (z.1, (fun a => spinAt (E := VectorBrownianSample 1) (J.labels a) z.2),
      fun i : Fin 0 => fieldAlong R J.level J.tree (J.labels (Fin.elim0 i)) 0 z.2 (Fin.elim0 i))
  have hs : Measurable sample := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_observationLeafSpin J.tree (J.labels i)).comp
      measurable_snd).prodMk (Measurable.of_eval fun i => Fin.elim0 i))
  have hf : Measurable (fun y : ObservedTreeSample 1 k 0 => F y.2.1) :=
    (measurable_of_finite F).comp measurable_snd.fst
  unfold scalarSpinIntegral
  rw [rawLaw_eq_on_levels R (varianceMap D ∘ G.level) J.level G.tree hφ]
  change _ = ∫ y, F y.2.1 ∂(rawLaw R J.level J.tree).map sample
  rw [integral_map hs.aemeasurable hf.aestronglyMeasurable]

private theorem oldScalarSpinIntegral (old : OldObservationLawStatement)
    (D : Trial) (hρ : 0 < D.ρ) {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (F : (Fin k → Configuration 1) → ℝ) :
    scalarSpinIntegral D A.after.original (fun σ => F (σ ∘ A.keep.spin)) =
      scalarSpinIntegral D H.original F := by
  let levels {n : ℕ} (G : OriginalTree n) := (Finset.range (G.depth + 1)).image G.level
  obtain ⟨hmono, h₀, h₁⟩ := varianceMap_order D hρ
  obtain ⟨φ, he⟩ := exists_orderIso_on_finset (varianceMap D) hmono h₀ h₁
    (levels H.original ∪ levels A.after.original)
  have memLevels {n : ℕ} (G : OriginalTree n) {d : ℕ} (hd : d ≤ G.depth) : G.level d ∈ levels G :=
    Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hd), rfl⟩
  have hOld (d : ℕ) (hd : d ≤ H.original.depth) :
      varianceMap D (H.original.level d) = φ (H.original.level d) :=
    (he _ (Finset.mem_union_left _ (memLevels _ hd))).symm
  have hNew (d : ℕ) (hd : d ≤ A.after.original.depth) :
      varianceMap D (A.after.original.level d) = φ (A.after.original.level d) :=
    (he _ (Finset.mem_union_right _ (memLevels _ hd))).symm
  let R := responseScalarRow D
  let A' := retimedAppend φ A
  have hlaw := old 1 k 0 R (responseScalarRow_admissible D hρ)
    (retimedHistory φ H) A' Fin.elim0 Fin.elim0
  let project := fun z : ObservedTreeSample 1 A.arity 0 => (z.1, z.2.1 ∘ A.keep.spin, z.2.2)
  have hp : Measurable project := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_pi_apply (A.keep.spin i)).comp
      measurable_snd.fst).prodMk measurable_snd.snd)
  have hf : Measurable (fun y : ObservedTreeSample 1 k 0 => F y.2.1) :=
    (measurable_of_finite F).comp measurable_snd.fst
  rw [scalarSpinIntegral_observed D A.after.original φ hNew,
    scalarSpinIntegral_observed D H.original φ hOld]
  have ePath : A'.keep.spin ∘ (Fin.elim0 : Fin 0 → Fin k) = (Fin.elim0 : Fin 0 → Fin A.arity) :=
    funext (fun i => i.elim0)
  rw [ePath] at hlaw
  change (observedTreeLaw R (retimedOriginal φ A.after.original) Fin.elim0 Fin.elim0).map project =
    observedTreeLaw R (retimedOriginal φ H.original) Fin.elim0 Fin.elim0 at hlaw
  change (∫ y, F (y.2.1 ∘ A.keep.spin) ∂observedTreeLaw R
      (retimedOriginal φ A.after.original) Fin.elim0 Fin.elim0) = _
  rw [← hlaw, integral_map hp.aemeasurable hf.aestronglyMeasurable]

private def scalarBlockTest {k : ℕ} (c : Fin 3 → Fin k × Fin k)
    (B : Finset (Fin 3)) (σ : Fin k → Configuration 1) : ℝ :=
  ∏ d ∈ B, Paper.spinSign (σ (c d).1 0) * Paper.spinSign (σ (c d).2 0)

private def firstSummand {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (u : A.FirstChoice) :
    ConnectedSummand A.base :=
  let U := u.apply A.first
  ⟨U.arity, U.after, U.keep.spin, (U.first, U.second), (U.first, U.second)⟩

private theorem scalarPairMoment_of_firstSummand (old : OldObservationLawStatement)
    {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    (A : ConnectedAppends D k) (u : A.FirstChoice) (v : A.SecondChoice u) (a b : Fin k)
    (B : Finset (Fin 3)) (hB : 2 ∉ B) :
    scalarPairMoment D (A.summand u v) a b B = scalarPairMoment D (firstSummand A u) a b B := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  let F := scalarBlockTest ((firstSummand A u).pair a b) B
  change scalarSpinIntegral D V.after.original (scalarBlockTest ((A.summand u v).pair a b) B) =
    scalarSpinIntegral D U.after.original F
  rw [← oldScalarSpinIntegral old D hρ V F]
  congr 1
  funext σ
  unfold scalarBlockTest F
  apply Finset.prod_congr rfl
  intro d hd
  have hcases : d = 0 ∨ d = 1 := by
    have hn : d ≠ 2 := fun h => hB (h ▸ hd)
    omega
  rcases hcases with rfl | rfl <;> rfl

private theorem scalarPairMoment_original_constant (old : OldObservationLawStatement)
    {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    (A : ConnectedAppends D k) (u : A.FirstChoice) (v : A.SecondChoice u) (a b : Fin k) :
    scalarPairMoment D (A.summand u v) a b {0} =
      scalarSpinIntegral D A.base.original (fun σ => Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0)) := by
  rw [scalarPairMoment_of_firstSummand old hρ A u v a b {0} (by decide)]
  let F := fun σ : Fin k → Configuration 1 => Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0)
  rw [← oldScalarSpinIntegral old D hρ (u.apply A.first) F]
  simp only [scalarPairMoment, scalarSpinIntegral, Finset.prod_singleton]
  rfl

@[expose] public def WithinMoveIntegrable {k : ℕ} (D : Trial) (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : Prop :=
  let μ := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  (∀ i, Integrable (fun a => F (.oldFresh i a)) μ) ∧
    (∀ᵐ a ∂μ, Integrable (fun b => F (.separate a b)) μ) ∧
    Integrable (fun a => ∫ b, F (.separate a b) ∂μ) μ ∧
    Integrable (fun a => cdf D (choiceAddress D H.skeleton a).2 * F (.same a)) μ ∧
    (∀ᵐ a ∂μ, Integrable (fun w => F (.branch a w)) (ν a)) ∧
    Integrable (fun a => ∫ w, F (.branch a w) ∂ν a) μ

@[expose] public def legalWithinMove {k : ℕ} (D : Trial) (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ a => legalChoice D H.skeleton a
  | .separate a b => legalChoice D H.skeleton a ∧ legalChoice D H.skeleton b
  | .same a => legalChoice D H.skeleton a
  | .branch a w => legalChoice D H.skeleton a ∧ w ∈ Ioo 0 (1 - D.s) ∧
      (choiceAddress D H.skeleton a).2 < freeQuantile D w

private theorem withinMoveIntegral_congr_legal {k : ℕ} (D : Trial) (H : HistoryTree k)
    (hk : 0 < k) {F G : WithinMove H.vertices k → ℝ}
    (h : ∀ u, legalWithinMove D H u → F u = G u) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  let μ := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have legal : ∀ᵐ a ∂μ, legalChoice D H.skeleton a := (addressRankMeasureLaw D _ k H.skeleton hk).2.1
  have old (i j : Fin k) :
      (if h : i ≠ j then F (.oldPair i j h) else 0) =
        (if h : i ≠ j then G (.oldPair i j h) else 0) := by
    split_ifs with hij
    · exact h _ trivial
    · rfl
  have fresh (i : Fin k) : (∫ a, F (.oldFresh i a) ∂μ) = ∫ a, G (.oldFresh i a) ∂μ :=
    integral_congr_ae (legal.mono fun a ha => h (.oldFresh i a) ha)
  have sep : (∫ a, ∫ b, F (.separate a b) ∂μ ∂μ) = ∫ a, ∫ b, G (.separate a b) ∂μ ∂μ :=
    integral_congr_ae (legal.mono fun a ha => integral_congr_ae
      (legal.mono fun b hb => h (.separate a b) ⟨ha, hb⟩))
  have same : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂μ) =
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂μ :=
    integral_congr_ae (legal.mono fun a ha => congrArg (_ * ·) (h (.same a) ha))
  have branch : (∫ a, ∫ w, F (.branch a w) ∂ν a ∂μ) = ∫ a, ∫ w, G (.branch a w) ∂ν a ∂μ := by
    apply integral_congr_ae
    filter_upwards [legal] with a ha
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo (0 : ℝ) (1 - D.s) := ae_restrict_mem measurableSet_Ioo
    let S := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hS : MeasurableSet S := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
      measurableSet_Ioi
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := S) hw, ae_restrict_mem (μ := freeRanks D.s) hS]
      with w hw hw'
    exact h (.branch a w) ⟨ha, hw, hw'⟩
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only [μ, ν] at fresh sep same branch
  simp only [old, fresh, sep, same, branch]

private theorem withinMoveIntegral_const_mul {k : ℕ} (D : Trial) (H : HistoryTree k)
    (c : ℝ) (F : WithinMove H.vertices k → ℝ) :
    withinMoveIntegral (D := D) H (fun i => c * F i) =
      c * withinMoveIntegral (D := D) H F := by
  have old (i j : Fin k) :
      (if i = j then 0 else if h : i ≠ j then c * F (.oldPair i j h) else 0) =
        c * (if i = j then 0 else if h : i ≠ j then F (.oldPair i j h) else 0) := by
    by_cases h : i = j <;> simp [h]
  unfold withinMoveIntegral rankedSourceEvaluation
  simp only [old, integral_zero, mul_zero, add_zero, integral_const_mul,
    ← Finset.mul_sum, mul_left_comm _ c]
  ring

private theorem withinMoveIntegral_sub {k : ℕ} (D : Trial) (H : HistoryTree k)
    {F G : WithinMove H.vertices k → ℝ}
    (hF : WithinMoveIntegrable D H F) (hG : WithinMoveIntegrable D H G) :
    withinMoveIntegral (D := D) H (fun i => F i - G i) =
      withinMoveIntegral (D := D) H F - withinMoveIntegral (D := D) H G := by
  rcases hF with ⟨hF₁, hF₂, hF₃, hF₄, hF₅, hF₆⟩
  rcases hG with ⟨hG₁, hG₂, hG₃, hG₄, hG₅, hG₆⟩
  have old (i j : Fin k) :
      (if i = j then 0 else if h : i ≠ j then F (.oldPair i j h) - G (.oldPair i j h) else 0) =
        (if i = j then 0 else if h : i ≠ j then F (.oldPair i j h) else 0) -
        (if i = j then 0 else if h : i ≠ j then G (.oldPair i j h) else 0) := by
    by_cases h : i = j <;> simp [h]
  let μ := addressRankMeasure D H.skeleton
  let ν := fun a => (freeRanks D.s).restrict
    {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hfresh (i : Fin k) := integral_sub (hF₁ i) (hG₁ i)
  have hsep : (∫ a, ∫ b, F (.separate a b) - G (.separate a b) ∂μ ∂μ) =
      (∫ a, ∫ b, F (.separate a b) ∂μ ∂μ) - (∫ a, ∫ b, G (.separate a b) ∂μ ∂μ) := by
    rw [← integral_sub hF₃ hG₃]
    apply integral_congr_ae
    filter_upwards [hF₂, hG₂] with a hFa hGa
    exact integral_sub hFa hGa
  have hbranch : (∫ a, ∫ w, F (.branch a w) - G (.branch a w) ∂ν a ∂μ) =
      (∫ a, ∫ w, F (.branch a w) ∂ν a ∂μ) - (∫ a, ∫ w, G (.branch a w) ∂ν a ∂μ) := by
    rw [← integral_sub hF₆ hG₆]
    apply integral_congr_ae
    filter_upwards [hF₅, hG₅] with a hFa hGa
    exact integral_sub hFa hGa
  have hsame := integral_sub hF₄ hG₄
  unfold withinMoveIntegral rankedSourceEvaluation
  simp only [old, integral_zero, mul_zero, add_zero, mul_sub]
  dsimp only [μ, ν] at hsep hbranch
  simp only [hfresh, hsep, hsame, hbranch, Finset.sum_sub_distrib]
  ring

private theorem WithinMoveIntegrable.const_mul {k : ℕ} {D : Trial} {H : HistoryTree k}
    {F : WithinMove H.vertices k → ℝ} (hF : WithinMoveIntegrable D H F) (c : ℝ) :
    WithinMoveIntegrable D H (fun i => c * F i) := by
  rcases hF with ⟨hF₁, hF₂, hF₃, hF₄, hF₅, hF₆⟩
  refine ⟨fun i => (hF₁ i).const_mul c, hF₂.mono (fun _ h => h.const_mul c), ?_, ?_,
    hF₅.mono (fun _ h => h.const_mul c), ?_⟩
  · simpa only [integral_const_mul] using hF₃.const_mul c
  · simpa only [mul_left_comm _ c] using hF₄.const_mul c
  · simpa only [integral_const_mul] using hF₆.const_mul c

private theorem WithinMoveIntegrable.sub {k : ℕ} {D : Trial} {H : HistoryTree k}
    {F G : WithinMove H.vertices k → ℝ}
    (hF : WithinMoveIntegrable D H F) (hG : WithinMoveIntegrable D H G) :
    WithinMoveIntegrable D H (fun i => F i - G i) := by
  rcases hF with ⟨hF₁, hF₂, hF₃, hF₄, hF₅, hF₆⟩
  rcases hG with ⟨hG₁, hG₂, hG₃, hG₄, hG₅, hG₆⟩
  have hsep := hF₂.mp (hG₂.mono (fun _ hG hF => hF.sub' hG))
  have hbranch := hF₅.mp (hG₅.mono (fun _ hG hF => hF.sub' hG))
  refine ⟨fun i => (hF₁ i).sub (hG₁ i), hsep, ?_, ?_, hbranch, ?_⟩
  · apply (hF₃.sub' hG₃).congr
    filter_upwards [hF₂, hG₂] with a hFa hGa
    exact (integral_sub hFa hGa).symm
  · simpa only [mul_sub] using hF₄.sub' hG₄
  · apply (hF₆.sub' hG₆).congr
    filter_upwards [hF₅, hG₅] with a hFa hGa
    exact (integral_sub hFa hGa).symm

@[expose] public def selectedTags {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (r s : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : Prop :=
  let X := A.summand u v
  atOriginalTag X.history X.first r ∧ atOriginalTag X.history X.second s

@[expose] public def firstTagWeight {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (r : Level)
    (u : A.FirstChoice) : ℝ :=
  let U := u.apply A.first
  if atOriginalTag U.after (U.first, U.second) r then 1 else 0

@[expose] public def selectedMoment {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (a b : Fin k)
    (r s : Level) (B : Finset (Fin 3)) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  if selectedTags A r s u v then scalarPairMoment D (A.summand u v) a b B else 0

private theorem selectedMomentFirstMass {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (mass : TaggedRestrictedMassStatement) {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) (hk : 0 < k)
    {r : Level} (hr : r ∈ physicalInterior) :
    withinMoveIntegral (D := D) A.base (firstTagWeight A r) = 0 :=
  mass D K tag htag hD k A.base A.first hk A.firstGeometry r hr

private theorem addressedAppend_arity_positive {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) : 0 < A.arity :=
  Nat.zero_lt_of_lt A.first.isLt

@[expose] public def secondTagWeight {D : Trial} {k : ℕ} (A : ConnectedAppends D k) (s : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let V := v.apply (A.second u)
  if atOriginalTag V.after (V.first, V.second) s then 1 else 0

private theorem secondTagMass {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (mass : TaggedRestrictedMassStatement) {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) {s : Level} (hs : s ∈ physicalInterior)
    (u : A.FirstChoice) :
    withinMoveIntegral (D := D) (u.apply A.first).after (secondTagWeight A s u) = 0 :=
  mass D K tag htag hD (u.apply A.first).arity (u.apply A.first).after (A.second u)
    (addressedAppend_arity_positive (u.apply A.first)) (A.secondGeometry u) s hs

private theorem selectedMoment_second_zero_of_factorization {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) (r s : Level) (u : A.FirstChoice)
    (mass : TaggedRestrictedMassStatement) {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) (hs : s ∈ physicalInterior)
    (g : ℝ) (h : ∀ v, legalWithinMove D (u.apply A.first).after v → selectedMoment A a b r s {2} u v =
      (g * firstTagWeight A r u) * secondTagWeight A s u v) :
    withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {2} u) = 0 := by
  rw [withinMoveIntegral_congr_legal D _ (addressedAppend_arity_positive _) h,
    withinMoveIntegral_const_mul, secondTagMass A mass htag hD hs u, mul_zero]

private theorem disconnected_of_conditional_moments {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) (r s : Level)
    (f g d₁ d₂ : ℝ) (e : A.FirstChoice → ℝ)
    (hOld : ∀ u, legalWithinMove D A.base u →
      ∀ v, legalWithinMove D (u.apply A.first).after v → selectedTags A r s u v →
      scalarPairMoment D (A.summand u v) a b {0} = f ∧
      scalarPairMoment D (A.summand u v) a b {1} = g ∧
      scalarPairMoment D (A.summand u v) a b {0, 1} = e u)
    (hInner : ∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      WithinMoveIntegrable D H (selectedMoment A a b r s {2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {1, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 1, 2} u))
    (hMoments : ∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {2} u) = 0 ∧
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {1, 2} u) =
        d₁ * firstTagWeight A r u ∧
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {0, 2} u) =
        d₂ * firstTagWeight A r u)
    (hJoint : WithinMoveIntegrable D A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {0, 1, 2} u)))
    (hWeight : WithinMoveIntegrable D A.base (firstTagWeight A r))
    (hMass : withinMoveIntegral (D := D) A.base (firstTagWeight A r) = 0) :
    restrictedCumulantSum D A a b r s = restrictedScalarJointMoment D A a b r s := by
  let C := fun u v => if selectedTags A r s u v then
    scalarSourceCumulant D (A.summand u v) a b else 0
  let m₂ := selectedMoment A a b r s {2}
  let m₁₂ := selectedMoment A a b r s {1, 2}
  let m₀₂ := selectedMoment A a b r s {0, 2}
  let m₀₁₂ := selectedMoment A a b r s {0, 1, 2}
  have expand (u : A.FirstChoice) (hu : legalWithinMove D A.base u)
      (v : A.SecondChoice u) (hv : legalWithinMove D (u.apply A.first).after v) :
      C u v = ((m₀₁₂ u v - f * m₁₂ u v) - g * m₀₂ u v) -
        (e u - 2 * f * g) * m₂ u v := by
    by_cases h : selectedTags A r s u v
    · obtain ⟨h₀, h₁, h₀₁⟩ := hOld u hu v hv h
      simp only [C, m₂, m₁₂, m₀₂, m₀₁₂, selectedMoment, ite_eq_left h, scalarSourceCumulant,
        h₀, h₁, h₀₁]
      ring
    · simp [C, m₂, m₁₂, m₀₂, m₀₁₂, selectedMoment, h]
  have inner (u : A.FirstChoice) (hu : legalWithinMove D A.base u) :
      withinMoveIntegral (D := D) (u.apply A.first).after (C u) =
      withinMoveIntegral (D := D) (u.apply A.first).after (m₀₁₂ u) -
        (f * d₁ + g * d₂) * firstTagWeight A r u := by
    let H := (u.apply A.first).after
    obtain ⟨hi₂, hi₁₂, hi₀₂, hi₀₁₂⟩ := hInner u hu
    obtain ⟨h₂, h₁₂, h₀₂⟩ := hMoments u hu
    change WithinMoveIntegrable D H (m₂ u) at hi₂
    change WithinMoveIntegrable D H (m₁₂ u) at hi₁₂
    change WithinMoveIntegrable D H (m₀₂ u) at hi₀₂
    change WithinMoveIntegrable D H (m₀₁₂ u) at hi₀₁₂
    have hi₁ := hi₀₁₂.sub (hi₁₂.const_mul f)
    have hi₂' := hi₁.sub (hi₀₂.const_mul g)
    change withinMoveIntegral (D := D) H _ = _
    rw [withinMoveIntegral_congr_legal D H (addressedAppend_arity_positive _) (expand u hu)]
    rw [withinMoveIntegral_sub D H hi₂' (hi₂.const_mul (e u - 2 * f * g)),
      withinMoveIntegral_sub D H hi₁ (hi₀₂.const_mul g),
      withinMoveIntegral_sub D H hi₀₁₂ (hi₁₂.const_mul f)]
    change withinMoveIntegral (D := D) H (m₂ u) = 0 at h₂
    change withinMoveIntegral (D := D) H (m₁₂ u) = _ at h₁₂
    change withinMoveIntegral (D := D) H (m₀₂ u) = _ at h₀₂
    simp only [withinMoveIntegral_const_mul, h₂, h₁₂, h₀₂, mul_zero, sub_zero]
    ring
  have hc : restrictedCumulantSum D A a b r s = A.integral C := by
    unfold restrictedCumulantSum
    congr 1
    funext u v
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hj : restrictedScalarJointMoment D A a b r s = A.integral m₀₁₂ := by
    unfold restrictedScalarJointMoment
    congr 1
    funext u v
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hc, hj]
  change withinMoveIntegral (D := D) A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (C u)) =
    withinMoveIntegral (D := D) A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (m₀₁₂ u))
  rw [withinMoveIntegral_congr_legal D A.base (Nat.zero_lt_of_lt a.isLt) inner]
  rw [withinMoveIntegral_sub D A.base hJoint (hWeight.const_mul _),
    withinMoveIntegral_const_mul, hMass, mul_zero, sub_zero]

private theorem sectionFive_positive_time {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (hD : SectionFive D K tag) : 0 < D.ρ := by
  cases tag with
  | ordinary => exact hD.2.2.2.1
  | hard =>
    obtain ⟨_, _, _, hpen⟩ := hD.2.2.2.2
    exact hpen.1
  | middle =>
    obtain ⟨_, _, _, hpen⟩ := hD.2.2.2.2
    exact hpen.1

private theorem disconnected_of_tagged_moments {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) {r s : Level}
    (mass : TaggedRestrictedMassStatement) (old : OldObservationLawStatement)
    {K : Constants D.β} {tag : TrialClass} (htag : tag ≠ .ordinary) (hD : SectionFive D K tag)
    (hr : r ∈ physicalInterior) (hs : s ∈ physicalInterior)
    (g h d₁ d₂ : ℝ)
    (hFirst : ∀ u, legalWithinMove D A.base u → ∀ v, legalWithinMove D (u.apply A.first).after v →
      selectedTags A r s u v → scalarPairMoment D (A.summand u v) a b {1} = g)
    (hSecond : ∀ u, legalWithinMove D A.base u → ∀ v, legalWithinMove D (u.apply A.first).after v →
      selectedMoment A a b r s {2} u v = (h * firstTagWeight A r u) * secondTagWeight A s u v)
    (hMixed : ∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {1, 2} u) = d₁ * firstTagWeight A r u ∧
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {0, 2} u) = d₂ * firstTagWeight A r u)
    (hInner : ∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      WithinMoveIntegrable D H (selectedMoment A a b r s {2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {1, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 1, 2} u))
    (hJoint : WithinMoveIntegrable D A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {0, 1, 2} u)))
    (hWeight : WithinMoveIntegrable D A.base (firstTagWeight A r)) :
    restrictedCumulantSum D A a b r s = restrictedScalarJointMoment D A a b r s := by
  let f := scalarSpinIntegral D A.base.original
    (fun σ => Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0))
  let e := fun u => scalarPairMoment D (firstSummand A u) a b {0, 1}
  have hρ := sectionFive_positive_time hD
  refine disconnected_of_conditional_moments A a b r s f g d₁ d₂ e ?_ hInner ?_ hJoint hWeight
    (selectedMomentFirstMass A mass htag hD (Nat.zero_lt_of_lt a.isLt) hr)
  · intro u hu v hv huv
    exact ⟨scalarPairMoment_original_constant old hρ A u v a b, hFirst u hu v hv huv,
      scalarPairMoment_of_firstSummand old hρ A u v a b {0, 1} (by decide)⟩
  · intro u hu
    exact ⟨selectedMoment_second_zero_of_factorization A a b r s u mass htag hD hs h (hSecond u hu),
      hMixed u hu⟩

@[expose] public def OnPrescribedPackets
    (P : ∀ {D : Trial} {k : ℕ}, ConnectedAppends D k → Fin k → Fin k → Level → Level → Prop) : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      (∀ A : singleForkAppendsChoice D p, P A.val 0 1 p p) ∧
      ∀ q ∈ freeSupport D ∩ physicalInterior, q ≤ p →
        ∀ (A : protectedAppendsChoice D p q) (r s : Level), r ∈ ({p,q} : Set Level) →
          s ∈ ({p,q} : Set Level) → P A.val 0 1 r s

@[expose] public def SingletonMomentsV3Statement : Prop :=
  OnPrescribedPackets (fun {D} {_} A a b r s =>
    ∃ g h : ℝ,
      (∀ u, legalWithinMove D A.base u → ∀ v,
        legalWithinMove D (u.apply A.first).after v → selectedTags A r s u v →
        scalarPairMoment D (A.summand u v) a b {1} = g) ∧
      (∀ u, legalWithinMove D A.base u → ∀ v,
        legalWithinMove D (u.apply A.first).after v →
        selectedMoment A a b r s {2} u v = (h * firstTagWeight A r u) * secondTagWeight A s u v))

@[expose] public def MixedMomentsV3Statement : Prop :=
  OnPrescribedPackets (fun {D} {_} A a b r s =>
    ∃ d₁ d₂ : ℝ, ∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {1, 2} u) = d₁ * firstTagWeight A r u ∧
      withinMoveIntegral (D := D) H (selectedMoment A a b r s {0, 2} u) = d₂ * firstTagWeight A r u)

@[expose] public def MaskedSectionsV3Statement : Prop :=
  OnPrescribedPackets (fun {D} {_} A a b r s =>
    (∀ u, legalWithinMove D A.base u → let H := (u.apply A.first).after
      WithinMoveIntegrable D H (selectedMoment A a b r s {2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {1, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 2} u) ∧
      WithinMoveIntegrable D H (selectedMoment A a b r s {0, 1, 2} u)) ∧
    WithinMoveIntegrable D A.base (fun u =>
      withinMoveIntegral (D := D) (u.apply A.first).after (selectedMoment A a b r s {0, 1, 2} u)) ∧
    WithinMoveIntegrable D A.base (firstTagWeight A r))

public theorem taggedDisconnectedV3_of_local_moments
    (mass : TaggedRestrictedMassStatement) (old : OldObservationLawStatement)
    (single : SingletonMomentsV3Statement) (mixed : MixedMomentsV3Statement)
    (sections : MaskedSectionsV3Statement) : TaggedDisconnectedCancellationV2Statement := by
  intro D K tag htag hD p hp
  obtain ⟨singleAt, singlePair⟩ := single D K tag htag hD p hp
  obtain ⟨mixedAt, mixedPair⟩ := mixed D K tag htag hD p hp
  obtain ⟨sectionsAt, sectionsPair⟩ := sections D K tag htag hD p hp
  refine ⟨?_, ?_⟩
  · intro A
    obtain ⟨g, h, hfirst, hsecond⟩ := singleAt A
    obtain ⟨d₁, d₂, hmixed⟩ := mixedAt A
    obtain ⟨inner, joint, weight⟩ := sectionsAt A
    exact disconnected_of_tagged_moments A.val 0 1 mass old htag hD hp.2 hp.2
      g h d₁ d₂ hfirst hsecond hmixed inner joint weight
  · intro q hq hqp A r s hr hs
    have interior (z : Level) (hz : z ∈ ({p,q} : Set Level)) : z ∈ physicalInterior := by
      rcases hz with hz | hz
      · exact (Set.mem_singleton_iff.mp (show z ∈ ({p} : Set Level) from hz)) ▸ hp.2
      · exact (Set.mem_singleton_iff.mp hz) ▸ hq.2
    obtain ⟨g, h, hfirst, hsecond⟩ := singlePair q hq hqp A r s hr hs
    obtain ⟨d₁, d₂, hmixed⟩ := mixedPair q hq hqp A r s hr hs
    obtain ⟨inner, joint, weight⟩ := sectionsPair q hq hqp A r s hr hs
    exact disconnected_of_tagged_moments A.val 0 1 mass old htag hD (interior r hr) (interior s hs)
      g h d₁ d₂ hfirst hsecond hmixed inner joint weight

end TaggedDisconnectedV3
end SKUpper
