module
public import SKUpper.Statements.IV.CompleteShellPriceParts

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

public theorem W.K_IV_4_2b_eac6d5fc0e16.main :
    SKUpper.CompleteShellPriceFarSublevelStatement := by
  intro D i m far Δ r c C e η hm hc hη he hgeom hcont hdisp
  letI : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    infer_instance
  let A := farShell D i m far
  let I := varianceMap D '' A
  let X := I ∩ {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}
  let T : Set ℝ := (fun p : Level => (p : ℝ)) '' X
  let B := farBalanceHull D i m far η
  let j := farRadius m
  let v := bandValue D.s i
  have hj : 0 < j := by
    dsimp [j, farRadius]
    positivity
  have hgeom' := hgeom
  dsimp [CompleteFarShellGeometryOn, A, I, v, j] at hgeom'
  rcases hgeom' with ⟨hmono, hAmeas, hApart, hIpart, hmass, hint, hrest⟩
  rcases hrest with ⟨hnonempty, hcdf, hderiv⟩
  have hIcoord : ∀ p ∈ I, j ≤ (p : ℝ) := by
    intro p hp
    rcases hp with ⟨q, hqA, rfl⟩
    have hq := hqA
    dsimp [A, farShell] at hq
    exact hq.2.2.2.2.2.1
  have hordered : ∀ x ∈ X, ∀ y ∈ X, x ≤ y →
      (y : ℝ) - (x : ℝ) ≤ 2*η/(c*j^2) := by
    intro x hx y hy hxy
    have hxI := hx.1
    have hyI := hy.1
    have hxpos : 0 < (x : ℝ) := lt_of_lt_of_le hj (hIcoord x hxI)
    have hypos : 0 < (y : ℝ) := lt_of_lt_of_le hj (hIcoord y hyI)
    let g : ℝ → ℝ := fun z => (imageGamma D z - z) / z
    have hxg : |g (x : ℝ)| ≤ η/j := by
      have := hx.2
      dsimp [g, scalarDisplacement] at this ⊢
      exact this
    have hyg : |g (y : ℝ)| ≤ η/j := by
      have := hy.2
      dsimp [g, scalarDisplacement] at this ⊢
      exact this
    by_cases heq : x = y
    · subst y
      simp
      positivity
    · have hlt : x < y := lt_of_le_of_ne hxy (by intro h; exact heq h)
      have hderivOn : ∀ z ∈ Icc (x : ℝ) (y : ℝ),
          ∃ a, c*j ≤ a ∧ HasDerivAt g a z := by
        intro z hz
        let zq : Level := ⟨z, by
          constructor
          · exact le_trans x.property.1 hz.1
          · exact le_trans hz.2 y.property.2⟩
        have hzq : zq ∈ Icc x y := by
          constructor
          · change (x : ℝ) ≤ z
            exact hz.1
          · change z ≤ (y : ℝ)
            exact hz.2
        have hzI : zq ∈ I := hIpart x hxI y hyI hzq
        rcases hderiv zq hzI with ⟨_, _, a, ha, hd⟩
        exact ⟨a, by simpa [j] using ha, by simpa [g, scalarDisplacement] using hd⟩
      have hcontOn : ContinuousOn g (Icc (x : ℝ) (y : ℝ)) := by
        intro z hz
        rcases hderivOn z hz with ⟨a, ha, hd⟩
        exact hd.continuousAt.continuousWithinAt
      have hdiffOn : DifferentiableOn ℝ g (Ioo (x : ℝ) (y : ℝ)) := by
        intro z hz
        rcases hderivOn z ⟨le_of_lt hz.1, le_of_lt hz.2⟩ with ⟨a, ha, hd⟩
        exact hd.differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope g hlt hcontOn hdiffOn with ⟨z, hz, hslope⟩
      rcases hderivOn z ⟨le_of_lt hz.1, le_of_lt hz.2⟩ with ⟨a, ha, hd⟩
      have hderivval : c*j ≤ deriv g z := by rw [hd.deriv]; exact ha
      have hsl : c*j ≤ (g (y : ℝ)-g (x : ℝ))/((y : ℝ)-(x : ℝ)) := by
        rw [← hslope]
        exact hderivval
      have hden : 0 < (y : ℝ)-(x : ℝ) := by
        rw [sub_pos]
        exact_mod_cast hlt
      have hsum : g (y : ℝ)-g (x : ℝ) ≤ 2*(η/j) := by
        have hya := abs_le.mp hyg
        have hxa := abs_le.mp hxg
        linarith
      have hnum := (le_div_iff₀ hden).mp hsl
      have hscaled := mul_le_mul_of_nonneg_right hnum (le_of_lt hj)
      have hscaled' : c*j^2*((y:ℝ)-(x:ℝ)) ≤ 2*η := by
        calc
          c*j^2*((y:ℝ)-(x:ℝ)) = (c*j*((y:ℝ)-(x:ℝ)))*j := by ring
          _ ≤ (g (y:ℝ)-g (x:ℝ))*j := hscaled
          _ ≤ 2*(η/j)*j := by gcongr
          _ = 2*η := by field_simp [ne_of_gt hj]
      have hdiff : (y : ℝ)-(x : ℝ) ≤ 2*η/(c*j^2) := by
        apply (le_div_iff₀ (mul_pos hc (sq_pos_of_pos hj))).2
        nlinarith [hscaled']
      exact hdiff
  have hpoint : ∀ x ∈ X, ∀ y ∈ X,
      |(x : ℝ) - (y : ℝ)| ≤ 2*η/(c*j^2) := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · have h := hordered x hx y hy hxy
      rw [abs_of_nonpos]
      · linarith
      · exact sub_nonpos.mpr (by exact_mod_cast hxy)
    · have h := hordered y hy x hx hyx
      rw [abs_of_nonneg]
      · exact h
      · exact sub_nonneg.mpr (by exact_mod_cast hyx)
  have hXlo : BddBelow X := ⟨0, by intro p hp; exact p.property.1⟩
  have hXhi : BddAbove X := ⟨1, by intro p hp; exact p.property.2⟩
  have hXsub : X ⊆ Icc (sInf X) (sSup X) := subset_Icc_csInf_csSup hXlo hXhi
  have hXle : X.Nonempty → sInf X ≤ sSup X := by
    intro hn
    rcases hn with ⟨p, hp⟩
    exact le_trans (csInf_le hXlo hp) (le_csSup hXhi hp)
  have hwidth : ∀ x ∈ B, ∀ y ∈ B, |(x : ℝ)-(y : ℝ)| ≤ 2*η/(c*j^2) := by
    intro x hx y hy
    by_cases hX : X = ∅
    · change x ∈ (if X = ∅ then ∅ else Icc (sInf X) (sSup X)) at hx
      simp [hX] at hx
    · have hXne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hX
      have hTne : T.Nonempty := by
        rcases (Set.nonempty_iff_ne_empty.mpr hX) with ⟨p, hp⟩
        exact ⟨(p:ℝ), ⟨p, hp, rfl⟩⟩
      have hTlo : BddBelow T := ⟨0, by rintro a ⟨p, hp, rfl⟩; exact p.property.1⟩
      have hThi : BddAbove T := ⟨1, by rintro a ⟨p, hp, rfl⟩; exact p.property.2⟩
      have hinf : ((sInf X : Level) : ℝ) = sInf T := by
        apply le_antisymm
        · apply le_csInf hTne
          rintro a ⟨p, hp, rfl⟩
          exact_mod_cast (csInf_le hXlo hp)
        · have hzero : 0 ≤ sInf T := le_csInf hTne (by rintro a ⟨p, hp, rfl⟩; exact p.property.1)
          obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hX
          have hupper : sInf T ≤ (p : ℝ) := csInf_le hTlo ⟨p, hp, rfl⟩
          have hleone : sInf T ≤ 1 := le_trans hupper p.property.2
          let q : Level := ⟨sInf T, ⟨hzero, hleone⟩⟩
          have hq : q ≤ sInf X := le_csInf (Set.nonempty_iff_ne_empty.mpr hX) (by
            intro z hz
            exact_mod_cast (csInf_le hTlo ⟨z, hz, rfl⟩))
          exact_mod_cast hq
      have hsup : ((sSup X : Level) : ℝ) = sSup T := by
        apply le_antisymm
        · have hzero : 0 ≤ sSup T := by
            obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hX
            exact le_trans p.property.1 (le_csSup hThi ⟨p, hp, rfl⟩)
          have hupper : sSup T ≤ 1 := csSup_le hTne (by rintro a ⟨p, hp, rfl⟩; exact p.property.2)
          let q : Level := ⟨sSup T, ⟨hzero, hupper⟩⟩
          have hq : sSup X ≤ q := csSup_le (Set.nonempty_iff_ne_empty.mpr hX) (by
            intro z hz
            have hz' : (z : ℝ) ∈ T := ⟨z, hz, rfl⟩
            have hzle : (z : ℝ) ≤ sSup T := le_csSup hThi hz'
            exact_mod_cast hzle)
          exact_mod_cast hq
        · apply csSup_le hTne
          rintro a ⟨p, hp, rfl⟩
          exact_mod_cast (le_csSup hXhi hp)
      have hbound : sSup T ≤ sInf T + 2*η/(c*j^2) := by
        apply csSup_le
        · exact hTne
        · intro a ha
          rcases ha with ⟨p, hp, rfl⟩
          have hlower : (p : ℝ)-2*η/(c*j^2) ≤ sInf T := by
            apply le_csInf
            · exact hTne
            · intro b hb
              rcases hb with ⟨q, hq, rfl⟩
              have hab := hpoint p hp q hq
              have := (abs_le.mp hab).2
              linarith
          linarith
      have hx' : (x : ℝ) ∈ Icc (sInf T) (sSup T) := by
        have hx'' : x ∈ Icc (sInf X) (sSup X) := by simpa [B, farBalanceHull, X, I, A, hX] using hx
        exact ⟨by rw [← hinf]; exact_mod_cast hx''.1, by rw [← hsup]; exact_mod_cast hx''.2⟩
      have hy' : (y : ℝ) ∈ Icc (sInf T) (sSup T) := by
        have hy'' : y ∈ Icc (sInf X) (sSup X) := by simpa [B, farBalanceHull, X, I, A, hX] using hy
        exact ⟨by rw [← hinf]; exact_mod_cast hy''.1, by rw [← hsup]; exact_mod_cast hy''.2⟩
      have hdiam : sSup T - sInf T ≤ 2*η/(c*j^2) := by linarith
      have hxy : (x : ℝ)-(y : ℝ) ≤ 2*η/(c*j^2) := by
        calc
          (x:ℝ)-(y:ℝ) ≤ sSup T - sInf T := by linarith [hx'.2, hy'.1]
          _ ≤ 2*η/(c*j^2) := hdiam
      have hyx : (y : ℝ)-(x : ℝ) ≤ 2*η/(c*j^2) := by
        calc
          (y:ℝ)-(x:ℝ) ≤ sSup T - sInf T := by linarith [hy'.2, hx'.1]
          _ ≤ 2*η/(c*j^2) := hdiam
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsubmass : ((freeMeasure D).restrict (A ∩ (varianceMap D ⁻¹' B))).real univ ≤ 2*v := by
    have hmass' := hmass
    rw [measureReal_restrict_apply_univ] at hmass'
    rw [measureReal_restrict_apply_univ]
    have hAfinite : (freeMeasure D) A ≠ ∞ := measure_ne_top (freeMeasure D) A
    calc
      (freeMeasure D).real (A ∩ varianceMap D ⁻¹' B) ≤ (freeMeasure D).real A :=
        measureReal_mono inter_subset_left hAfinite
      _ ≤ 2*v := hmass'
  refine ⟨hwidth, ?_, ?_⟩
  · exact hsubmass
  classical
  let L : Set Level := if X = ∅ then A else A ∩ varianceMap D ⁻¹' Iio (sInf X)
  let R : Set Level := if X = ∅ then ∅ else A ∩ varianceMap D ⁻¹' Ioi (sSup X)
  have hLmeas : MeasurableSet L := by
    by_cases hX : X = ∅
    · simpa [L, hX, A] using hAmeas
    · simp only [L, hX, if_false]
      exact hAmeas.inter (MeasurableSet.preimage (measurableSet_Iio) hcont.measurable)
  have hRmeas : MeasurableSet R := by
    by_cases hX : X = ∅
    · simp [R, hX]
    · simp only [R, hX, if_false]
      exact hAmeas.inter (MeasurableSet.preimage (measurableSet_Ioi) hcont.measurable)
  have hparts : IsIntervalPart L ∧ IsIntervalPart R := by
    by_cases hX : X = ∅
    · constructor
      · simpa [L, hX, A] using hApart
      · intro x hx y hy z hz
        simp [R, hX] at hx
    · constructor
      · intro x hx y hy z hz
        have hx' : x ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) := by simpa [L, hX] using hx
        have hy' : y ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) := by simpa [L, hX] using hy
        have hxA : x ∈ A := hx'.1
        have hyA : y ∈ A := hy'.1
        have hzA := hApart x hxA y hyA hz
        have hzmap₁ : varianceMap D z ≤ varianceMap D y := hmono.monotone hz.2
        have hzmap₂ : varianceMap D z < sInf X := by
          have := hy'.2
          exact lt_of_le_of_lt hzmap₁ this
        simpa [L, hX] using (show z ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) from ⟨hzA, hzmap₂⟩)
      · intro x hx y hy z hz
        have hx' : x ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) := by simpa [R, hX] using hx
        have hy' : y ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) := by simpa [R, hX] using hy
        have hxA : x ∈ A := hx'.1
        have hyA : y ∈ A := hy'.1
        have hzA := hApart x hxA y hyA hz
        have hzmap : sSup X < varianceMap D z := by
          have hxcut := hx'.2
          have hzmap₁ : varianceMap D x ≤ varianceMap D z := hmono.monotone hz.1
          exact lt_of_lt_of_le hxcut hzmap₁
        simpa [R, hX] using (show z ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) from ⟨hzA, hzmap⟩)
  have hunion : L ∪ R = A \ (varianceMap D ⁻¹' B) := by
    by_cases hX : X = ∅
    · simp [L, R, B, farBalanceHull, X, I, A, hX]
    · ext q
      constructor
      · intro hq
        rcases hq with hq | hq
        · have hq' : q ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) := by simpa [L, hX] using hq
          have hqA : q ∈ A := hq'.1
          have hqmap : varianceMap D q < sInf X := by
            have hq' : q ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) := by simpa [L, hX] using hq
            exact hq'.2
          have hnotB : varianceMap D q ∉ Icc (sInf X) (sSup X) := by simp [hqmap]
          exact ⟨hqA, by simpa [B, farBalanceHull, X, I, A, hX] using hnotB⟩
        · have hq' : q ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) := by simpa [R, hX] using hq
          have hqA : q ∈ A := hq'.1
          have hqmap : sSup X < varianceMap D q := by
            exact hq'.2
          have hnotB : varianceMap D q ∉ Icc (sInf X) (sSup X) := by simp [hqmap]
          exact ⟨hqA, by simpa [B, farBalanceHull, X, I, A, hX] using hnotB⟩
      · intro hq
        rcases hq with ⟨hqA, hqnotB⟩
        have hqnotIcc : varianceMap D q ∉ Icc (sInf X) (sSup X) := by
          simpa [B, farBalanceHull, X, I, A, hX] using hqnotB
        simp only [Set.mem_Icc, not_and_or, not_le] at hqnotIcc
        rcases hqnotIcc with hleft | hright
        · left
          simpa [L, hX] using (show q ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) from ⟨hqA, hleft⟩)
        · right
          simpa [R, hX] using (show q ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) from ⟨hqA, hright⟩)
  have hdisj : Disjoint L R := by
    by_cases hX : X = ∅
    · simp [L, R, hX]
    · apply Set.disjoint_left.mpr
      intro q hqL hqR
      have hXle' := hXle (Set.nonempty_iff_ne_empty.mpr hX)
      have hqL'' : q ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) := by simpa [L, hX] using hqL
      have hqR'' : q ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) := by simpa [R, hX] using hqR
      have hqL' : varianceMap D q < sInf X := hqL''.2
      have hqR' : sSup X < varianceMap D q := hqR''.2
      exact (not_lt_of_ge hXle') (lt_trans hqR' hqL')
  have hprice : ((freeMeasure D).restrict L).real univ +
      ((freeMeasure D).restrict R).real univ ≤ e/η := by
    let μ := (freeMeasure D).restrict A
    let f : Level → ℝ := fun q => |scalarDisplacement D (varianceMap D q)|
    let bad : Set Level := {q | η ≤ f q}
    have hfint : Integrable f μ := by
      simpa [f, μ, A] using hint
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (μ := μ) (f := f) (Filter.Eventually.of_forall fun q => abs_nonneg _) hfint η
    have htail : L ∪ R ⊆ bad := by
      intro q hq
      have hqA : q ∈ A := by
        rcases hq with h | h
        · by_cases hX : X = ∅
          · simpa [L, hX] using h
          · have h' : q ∈ A ∩ varianceMap D ⁻¹' Iio (sInf X) := by simpa [L, hX] using h
            exact h'.1
        · by_cases hX : X = ∅
          · simp [R, hX] at h
          · have h' : q ∈ A ∩ varianceMap D ⁻¹' Ioi (sSup X) := by simpa [R, hX] using h
            exact h'.1
      have hqscalar : j ≤ (varianceMap D q : ℝ) := by
        have hq' := hqA
        dsimp [A, farShell] at hq'
        exact hq'.2.2.2.2.2.1
      have hqnot : varianceMap D q ∉ B := by
        have hq' : q ∈ A \ (varianceMap D ⁻¹' B) := by rw [← hunion]; exact hq
        exact hq'.2
      have hratio : η/j < |scalarDisplacement D (varianceMap D q) / (varianceMap D q : ℝ)| := by
        by_cases hX : X = ∅
        · have hnotX : varianceMap D q ∉ X := by
            intro hh
            simp [hX] at hh
          have hI : varianceMap D q ∈ I := ⟨q, hqA, rfl⟩
          have : ¬ |scalarDisplacement D (varianceMap D q) / (varianceMap D q : ℝ)| ≤ η/j := by
            intro hh
            exact hnotX ⟨hI, hh⟩
          exact lt_of_not_ge this
        · have hnotIcc : varianceMap D q ∉ Icc (sInf X) (sSup X) := by
            have hnotHull : varianceMap D q ∉
                (if X = ∅ then ∅ else Icc (sInf X) (sSup X)) := by
              simpa [B, farBalanceHull, X, I, A] using hqnot
            simpa [hX] using hnotHull
          have hnotX : varianceMap D q ∉ X := by
            intro hh
            exact hnotIcc (hXsub hh)
          have hI : varianceMap D q ∈ I := ⟨q, hqA, rfl⟩
          have : ¬ |scalarDisplacement D (varianceMap D q) / (varianceMap D q : ℝ)| ≤ η/j := by
            intro hh
            exact hnotX ⟨hI, hh⟩
          exact lt_of_not_ge this
      have hηabs : η ≤ |scalarDisplacement D (varianceMap D q)| := by
        have hp : 0 < (varianceMap D q : ℝ) := lt_of_lt_of_le hj hqscalar
        have habs : η/j * (varianceMap D q : ℝ) <
            |scalarDisplacement D (varianceMap D q) / (varianceMap D q : ℝ)| * (varianceMap D q : ℝ) :=
          mul_lt_mul_of_pos_right hratio hp
        have hcancel : |scalarDisplacement D (varianceMap D q) /
            (varianceMap D q : ℝ)| * (varianceMap D q : ℝ) =
            |scalarDisplacement D (varianceMap D q)| := by
          rw [abs_div, abs_of_pos hp]
          field_simp
        rw [hcancel] at habs
        have hjp : 1 ≤ (varianceMap D q : ℝ)/j := by
          exact (le_div_iff₀ hj).2 (by nlinarith [hqscalar])
        have hjη : η ≤ η/j * (varianceMap D q : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hjp (le_of_lt hη)
          have hratio : η/j * (varianceMap D q : ℝ) = η*((varianceMap D q : ℝ)/j) := by ring
          rw [hratio]
          simpa only [mul_one] using hmul
        linarith
      exact hηabs
    have hμunion : μ.real (L ∪ R) = μ.real L + μ.real R := by
      exact measureReal_union hdisj hRmeas (measure_ne_top μ L) (measure_ne_top μ R)
    have hLsub : L ⊆ A := by
      by_cases hX : X = ∅ <;> simp [L, hX]
    have hRsub : R ⊆ A := by
      by_cases hX : X = ∅ <;> simp [R, hX]
    have hμL : μ.real L = ((freeMeasure D).restrict L).real univ := by
      rw [measureReal_restrict_apply hLmeas, inter_eq_left.mpr hLsub,
        measureReal_restrict_apply_univ]
    have hμR : μ.real R = ((freeMeasure D).restrict R).real univ := by
      rw [measureReal_restrict_apply hRmeas, inter_eq_left.mpr hRsub,
        measureReal_restrict_apply_univ]
    have hbad : μ.real (L ∪ R) ≤ μ.real bad := by
      exact measureReal_mono htail (measure_ne_top μ bad)
    have hIneq : η * (μ.real L + μ.real R) ≤ e := by
      have hdisp' : ∫ q, f q ∂μ = farShellDisplacement D i m far := by
        rfl
      calc
        η * (μ.real L + μ.real R) = η * μ.real (L ∪ R) := by rw [hμunion]
        _ ≤ η * μ.real bad := mul_le_mul_of_nonneg_left hbad (le_of_lt hη)
        _ ≤ ∫ q, f q ∂μ := hmark
        _ ≤ e := by rw [hdisp']; exact hdisp
    rw [← hμL, ← hμR]
    exact (le_div_iff₀ hη).2 (by nlinarith [hIneq])
  exact ⟨L, R, hunion, hdisj, hLmeas, hRmeas, hparts.1, hparts.2, hprice⟩

end SKUpper
end
