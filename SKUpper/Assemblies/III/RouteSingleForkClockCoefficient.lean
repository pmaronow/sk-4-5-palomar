module
public import SKUpper.Assemblies.III.RouteSingleForkClockCells
import all SKUpper.Assemblies.III.RouteSingleForkClockCells
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedCanonicalRowMonomialV1

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route

open Marked.NativeSchedule

private def ClockMonomialOn (D : Trial) (S : Set SingleForkExterior)
    (f : SingleForkExterior → ℝ) (n : ℕ) : Prop :=
  ∃ c : ℝ, ∃ e ≤ n, EqOn f (fun q => c * (cdf D q.val)^e) S

private theorem ClockMonomialOn.const {D : Trial} {S : Set SingleForkExterior} (c : ℝ) :
    ClockMonomialOn D S (fun _ => c) 0 :=
  ⟨c, 0, le_rfl, fun _ _ => by simp⟩

private theorem ClockMonomialOn.raise {D : Trial} {S : Set SingleForkExterior}
    {f : SingleForkExterior → ℝ} {n m : ℕ}
    (hf : ClockMonomialOn D S f n) (h : n ≤ m) : ClockMonomialOn D S f m := by
  obtain ⟨c,e,he,hEq⟩ := hf
  exact ⟨c,e,he.trans h,hEq⟩

private theorem ClockMonomialOn.congr {D : Trial} {S : Set SingleForkExterior}
    {f g : SingleForkExterior → ℝ} {n : ℕ}
    (hf : ClockMonomialOn D S f n) (h : EqOn g f S) : ClockMonomialOn D S g n := by
  obtain ⟨c,e,he,hEq⟩ := hf
  exact ⟨c,e,he,h.trans hEq⟩

private theorem ClockMonomialOn.mul {D : Trial} {S : Set SingleForkExterior}
    {f g : SingleForkExterior → ℝ} {n m : ℕ}
    (hf : ClockMonomialOn D S f n) (hg : ClockMonomialOn D S g m) :
    ClockMonomialOn D S (fun w => f w * g w) (n+m) := by
  obtain ⟨c,e,he,hEq⟩ := hf
  obtain ⟨d,b,hb,hEg⟩ := hg
  refine ⟨c*d,e+b,add_le_add he hb,?_⟩
  intro w hw
  dsimp only
  rw [hEq hw,hEg hw,pow_add]
  ring

private theorem cdf_clock_monomial {D : Trial} {S : Set SingleForkExterior}
    {f : SingleForkExterior → Level}
    (h : SingleForkClockLevelOn S f) :
    ClockMonomialOn D S (fun w => cdf D (f w)) 1 := by
  rcases h with h | ⟨q,h⟩
  · exact ⟨1,1,le_rfl,fun w hw => by dsimp only; rw [h hw, pow_one, one_mul]⟩
  · exact ((ClockMonomialOn.const (D := D) (S := S) (cdf D q)).raise (by decide)).congr
      (fun w hw => congrArg (fun q : Level => cdf D q) (h hw))

private theorem address_clock_monomial {D : Trial} {S : Set SingleForkExterior} {v k : ℕ}
    (T : SingleForkExterior → MarkedSkeleton v k) (a : AddressSlot v) (r : ℝ)
    (degree : Fin (v+1) → ℕ)
    (hdegrees : ∀ i, EqOn (fun w => outgoingCount (T w) i) (fun _ => degree i) S)
    (levels : ∀ i, SingleForkClockLevelOn S (fun w => (T w).level i))
    (legal : ∀ w ∈ S, legalChoice D (T w) (a.sample r)) :
    ClockMonomialOn D S (fun w => addressCoefficient D (T w) (a.sample r)) 1 := by
  cases a with
  | structural i =>
    have h := (ClockMonomialOn.const (D := D) (S := S) ((degree i : ℝ)-1)).mul
      (cdf_clock_monomial (levels i))
    refine h.congr ?_
    intro w hw
    have hwLegal : legalChoice D (T w) (Sum.inl i) := legal w hw
    simp only [addressCoefficient, AddressSlot.sample, ite_eq_left hwLegal, hdegrees i hw]
  | free i =>
    apply ((ClockMonomialOn.const (D := D) (S := S) 1).raise (by decide)).congr
    intro w hw
    have hwLegal : legalChoice D (T w) (Sum.inr (i,r)) := legal w hw
    simp only [addressCoefficient, AddressSlot.sample]
    exact ite_eq_left hwLegal

private theorem move_clock_monomial {D : Trial} {S : Set SingleForkExterior} {v k : ℕ}
    (T : SingleForkExterior → MarkedSkeleton v k) (u : MoveSlot v k) (r : ℝ × ℝ)
    (degree : Fin (v+1) → ℕ)
    (hdegrees : ∀ i, EqOn (fun w => outgoingCount (T w) i) (fun _ => degree i) S)
    (levels : ∀ i, SingleForkClockLevelOn S (fun w => (T w).level i))
    (legal : ∀ w ∈ S, legalMove D (T w) (u.sample r)) :
    ClockMonomialOn D S (fun w => (u.sample r).coefficient D (T w)) 2 := by
  cases u with
  | oldPair ij => exact (ClockMonomialOn.const 1).raise (by decide)
  | oldFresh i a =>
    have h := address_clock_monomial T a r.1 degree hdegrees levels legal
    exact ((ClockMonomialOn.const (-2)).mul h).raise (by decide)
  | separate a b =>
    have left := address_clock_monomial T a r.1 degree hdegrees levels
      (fun w hw => (legal w hw).1)
    have right := address_clock_monomial T b r.2 degree hdegrees levels
      (fun w hw => (legal w hw).2)
    exact left.mul right
  | same a =>
    have h := address_clock_monomial T a r.1 degree hdegrees levels legal
    have level : SingleForkClockLevelOn S (fun w => (choiceAddress D (T w) (a.sample r.1)).2) := by
      cases a with
      | structural i => exact levels i
      | free i => exact Or.inr ⟨freeQuantile D r.1,fun _ _ => rfl⟩
    exact (cdf_clock_monomial level).mul h
  | branch a =>
    have h := address_clock_monomial T a r.1 degree hdegrees levels
      (fun w hw => (legal w hw).1)
    apply (h.raise (by decide)).congr
    intro w hw
    exact ite_eq_left (legal w hw).2

theorem singleForkScheduledWeight_monomial_on {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (occ : J.occupied.Nonempty)
    (w v : ℝ × ℝ) (hw : J.left.canonical w = w) :
    ∃ c : ℝ, ∃ e ≤ (4 : ℕ),
      EqOn (fun q => (J.row g).coefficient ((q,w),v))
        (fun q => c * (cdf D q.val)^e) (singleForkScheduledClockCell J w v) := by
  let S := singleForkScheduledClockCell J w v
  let T₀ := fun q : SingleForkExterior => (singleForkFamily.history q).skeleton
  let T₁ := fun q : SingleForkExterior => (J.firstCell.output.history (firstFiberAt J w q)).skeleton
  have sub : S ⊆ firstClockCell J w := fun q h => ((mem_clockCell_iff J w v q).mp h).1
  have legalLeft (q : SingleForkExterior) (hq : q ∈ S) : legalMove D (T₀ q) (J.left.sample w) := by
    have he := firstFiberAt_eq J w (sub hq)
    have h := firstValid_of_occupied J occ (firstFiberAt J w q)
    rw [he] at h
    exact legal_of_valid _ _ h
  have legalRight (q : SingleForkExterior) (hq : q ∈ S) :
      legalMove D (T₁ q) (J.right.sample v) := by
    have he := ((mem_clockCell_iff J w v q).mp hq).2
    have h := secondValid_of_occupied J occ ⟨(firstFiberAt J w q,v),he⟩
    exact legal_of_valid _ _ h
  have h₀ := move_clock_monomial T₀ J.left w (outgoingCount singleForkFamily.ref.skeleton)
    (fun _ _ _ => rfl) (fun i => (singleForkBase_level_clock i).mono (subset_univ S)) legalLeft
  have h₁ := move_clock_monomial T₁ J.right v (outgoingCount J.firstCell.output.ref.skeleton)
    (fun _ _ _ => rfl) (fun i => (firstOutput_clock g J occ w i).mono sub) legalRight
  have hh : ClockMonomialOn D S (fun q => (J.row g).coefficient ((q,w),v)) 4 := by
    apply (h₀.mul h₁).congr
    intro q hq
    have he := ((mem_clockCell_iff J w v q).mp hq).2
    let p : J.secondFiber := ⟨(firstFiberAt J w q,v),he⟩
    have hfirst : p.val.1.val = (q,w) := firstFiberAt_eq J w (sub hq)
    have hf : J.flatten p = ((q,w),v) := Prod.ext hfirst rfl
    have hc : J.left.canonical p.val.1.val.2 = p.val.1.val.2 := by rw [hfirst,hw]
    have h := J.row_coefficient_flatten g p hc
    rw [hf] at h
    refine h.trans ?_
    unfold RowIndex.coefficient
    rw [hfirst]
  exact hh

def singleForkScheduledClockWeight {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (w v : ℝ × ℝ) (q : Level) : ℝ :=
  if hq : q ∈ Ioo (0 : Level) 1 then
    J.occupied.indicator (fun z => (J.row g).coefficient z) ((⟨q,hq⟩,w),v)
  else 0

private theorem scheduled_occupied_iff {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (q : SingleForkExterior) (w v : ℝ × ℝ) :
    ((q,w),v) ∈ J.occupied ↔ q ∈ singleForkScheduledClockCell J w v ∧
      J.left.canonical w = w ∧ J.right.canonical v = v ∧ (J.row g).coefficient ((q,w),v) ≠ 0 := by
  constructor
  · rintro ⟨p, hs, hf⟩
    have h₀ : p.val.1.val = (q,w) := congrArg Prod.fst hf
    have h₁ : p.val.2 = v := congrArg Prod.snd hf
    have hleft := hs.1
    have hright := hs.2.1
    rw [h₀] at hleft
    rw [h₁] at hright
    have h := J.row_coefficient_flatten g p hs.1
    rw [hf] at h
    exact ⟨⟨p,hf⟩,hleft,hright,fun h0 => hs.2.2 (h.symm.trans h0)⟩
  · rintro ⟨⟨p,hp⟩, hl, hr, hn⟩
    have h₀ : p.val.1.val = (q,w) := congrArg Prod.fst hp
    have h₁ : p.val.2 = v := congrArg Prod.snd hp
    have hc : J.left.canonical p.val.1.val.2 = p.val.1.val.2 := by rw [h₀,hl]
    have hd : J.right.canonical p.val.2 = p.val.2 := by rw [h₁,hr]
    have h := J.row_coefficient_flatten g p hc
    rw [hp] at h
    exact ⟨p, ⟨hc,hd,fun h0 => hn (h.trans h0)⟩, hp⟩

private theorem rowCoefficient_abs_le {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    |(J.row g).coefficient z| ≤ 64 := by
  let C := J.row g
  let q := z.1.1
  let U := C.firstAppend q z.1.2
  let u := C.firstMove q z.1.2
  let v := C.secondMove q z.1.2 z.2
  have hu : |u.coefficient D (singleForkFamily.history q).skeleton| ≤ 4 := by
    have h := reservedMoveWeightBound D (singleForkFamily.history q).skeleton u
      (L := 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have n : (U.arity : ℝ) ≤ 4 := by
    exact_mod_cast (Marked.addressedAppend_arity_bounds U).2
  have hv : |v.coefficient D U.after.skeleton| ≤ 16 := by
    have h := reservedMoveWeightBound D U.after.skeleton v (L := 4) (by norm_num) n
    norm_num at h
    exact h
  change |u.coefficient D (singleForkFamily.history q).skeleton * v.coefficient D U.after.skeleton| ≤ _
  rw [abs_mul]
  exact (mul_le_mul hu hv (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem clockCell_image_ordered {S : Set SingleForkExterior} (hs : S.OrdConnected) :
    (Subtype.val '' S : Set Level).OrdConnected := by
  constructor
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ q hq
  let x : SingleForkExterior := ⟨q,a.property.1.trans_le hq.1,hq.2.trans_lt b.property.2⟩
  exact ⟨x, hs.out ha hb (show x ∈ Icc a b from hq),rfl⟩

private theorem cdfMonomial_variation {D : Trial} {S : Set Level} (a : ℝ) (n : ℕ)
    {A : ℝ} (bound : ∀ q ∈ S, |a * (cdf D q)^n| ≤ A) :
    eVariationOn (fun q : Level => a * (cdf D q)^n) S ≤ ENNReal.ofReal A := by
  let g := fun q : Level => |a| * (cdf D q)^n
  have nonneg (q : Level) : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
  have powMono : Monotone (fun q : Level => (cdf D q)^n) :=
    fun x y h => pow_le_pow_left₀ (nonneg x) (Paper.parisiCDF_monotone _ h) _
  have hMono : Monotone g := fun x y h => mul_le_mul_of_nonneg_left (powMono h) (abs_nonneg _)
  have gNonneg (q : Level) : 0 ≤ g q := mul_nonneg (abs_nonneg _) (pow_nonneg (nonneg q) _)
  have hG (q : Level) : g q = |a * (cdf D q)^n| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (nonneg q) n)]
  have hAbs (x y : Level) (h : x ≤ y) :
      |a * (cdf D y)^n - a * (cdf D x)^n| = g y - g x := by
    dsimp only [g]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (powMono h))]
  unfold eVariationOn
  refine iSup_le fun ⟨m,⟨u,um,hs⟩⟩ => ?_
  calc
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal (g (u (j+1)) - g (u j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [edist_dist, Real.dist_eq, hAbs _ _ (um (Nat.le_succ _))]
    _ = ENNReal.ofReal (g (u m) - g (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sub_nonneg.mpr (hMono (um (Nat.le_succ _))))]
      exact congrArg ENNReal.ofReal (Finset.sum_range_sub (g ∘ u) m)
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((sub_le_self _ (gNonneg _)).trans (by
      rw [hG]
      exact bound (u m) (hs m)))

private theorem clockWeight_eq_zero {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (w v : ℝ × ℝ)
    (h : ∀ q : SingleForkExterior, ((q,w),v) ∉ J.occupied) :
    singleForkScheduledClockWeight g J w v = fun _ => 0 := by
  funext q
  by_cases hq : q ∈ Ioo (0 : Level) 1
  · exact (dite_eq_left hq).trans (indicator_of_notMem (h ⟨q,hq⟩) _)
  · exact dite_eq_right hq

theorem singleForkScheduledClockWeight_variation {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (w v : ℝ × ℝ) :
    (∀ q, |singleForkScheduledClockWeight g J w v q| ≤ 64) ∧
      eVariationOn (singleForkScheduledClockWeight g J w v) univ ≤ ENNReal.ofReal 192 := by
  by_cases active : ∃ q : SingleForkExterior, ((q,w),v) ∈ J.occupied
  · obtain ⟨x, hx⟩ := active
    have occ : J.occupied.Nonempty := ⟨_,hx⟩
    have hc := (scheduled_occupied_iff g J x w v).mp hx
    have hw := hc.2.1
    have hv := hc.2.2.1
    let S := singleForkScheduledClockCell J w v
    let T : Set Level := Subtype.val '' S
    obtain ⟨a,n,_,hmono⟩ := singleForkScheduledWeight_monomial_on g J occ w v hw
    let f := fun q : Level => a * (cdf D q)^n
    have amp : ∀ q ∈ T, |f q| ≤ 64 := by
      rintro _ ⟨q,hq,rfl⟩
      simpa only [hmono hq] using rowCoefficient_abs_le g J ((q,w),v)
    have hf : singleForkScheduledClockWeight g J w v = T.indicator f := by
      funext q
      by_cases hq : q ∈ Ioo (0 : Level) 1
      · let x : SingleForkExterior := ⟨q,hq⟩
        have mem : q ∈ T ↔ x ∈ S := by
          constructor
          · rintro ⟨y,hy,he⟩
            exact (Subtype.ext he : y = x) ▸ hy
          · exact fun h => ⟨x,h,rfl⟩
        rw [singleForkScheduledClockWeight, dite_eq_left hq]
        by_cases hS : x ∈ S
        · rw [indicator_of_mem (mem.mpr hS)]
          change J.occupied.indicator _ ((x,w),v) = a * (cdf D x.val)^n
          have hvalue : (J.row g).coefficient ((x,w),v) = a * (cdf D x.val)^n := hmono hS
          rw [← hvalue]
          by_cases hz : (J.row g).coefficient ((x,w),v) = 0
          · by_cases hO : ((x,w),v) ∈ J.occupied
            · exact indicator_of_mem hO _
            · rw [indicator_of_notMem hO _, hz]
          · exact indicator_of_mem ((scheduled_occupied_iff g J x w v).mpr ⟨hS,hw,hv,hz⟩) _
        · have hO : ((x,w),v) ∉ J.occupied :=
            fun h => hS ((scheduled_occupied_iff g J x w v).mp h).1
          rw [indicator_of_notMem hO _, indicator_of_notMem (mt mem.mp hS) _]
      · have hT : q ∉ T := by
          rintro ⟨x,_,rfl⟩
          exact hq x.property
        rw [singleForkScheduledClockWeight, dite_eq_right hq, indicator_of_notMem hT _]
    rw [hf]
    have hOrd : T.OrdConnected := clockCell_image_ordered (singleForkScheduledClockCell_ordered g J occ w v)
    have hVar : eVariationOn f T ≤ ENNReal.ofReal 64 := cdfMonomial_variation a n amp
    simpa only [show (64 : ℝ) + 2 * 64 = 192 by norm_num] using
      singleForkOrderedCell_indicator_variation hOrd f
        (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 64) amp hVar
  · rw [clockWeight_eq_zero g J w v (fun q h => active ⟨q,h⟩)]
    simp [eVariationOn]

theorem singleForkScheduledClockWeightedRow_variation {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (w v : ℝ × ℝ)
    (value : Level → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (amp : ∀ q, |value q| ≤ B)
    (variation : eVariationOn value univ ≤ ENNReal.ofReal B) :
    (∀ q, |singleForkScheduledClockWeight g J w v q * value q| ≤ 64 * B) ∧
      eVariationOn (fun q => singleForkScheduledClockWeight g J w v q * value q)
        univ ≤ ENNReal.ofReal (256 * B) := by
  obtain ⟨hwa, hwv⟩ := singleForkScheduledClockWeight_variation g J w v
  have h := singleForkWeightedCell_variation (s := univ)
    (by norm_num : (0 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 192) hB
    (fun q _ => amp q) variation (fun q _ => hwa q) hwv
  exact ⟨fun q => h.1 q (mem_univ _),
    by simpa only [show (64 : ℝ) + 192 = 256 by norm_num] using h.2⟩

end SKUpper.Route
