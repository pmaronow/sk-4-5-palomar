module
public import SKUpper.Statements.IV.CurvatureCutsParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

private theorem intervalPart_inter_Iio {A : Set Level} (hA : IsIntervalPart A) (c : Level) :
    IsIntervalPart (A ∩ Iio c) := by
  intro x hx y hy z hz
  refine ⟨hA x hx.1 y hy.1 hz, ?_⟩
  exact lt_of_le_of_lt hz.2 hy.2

private theorem intervalPart_inter_Ioi {A : Set Level} (hA : IsIntervalPart A) (c : Level) :
    IsIntervalPart (A ∩ Ioi c) := by
  intro x hx y hy z hz
  refine ⟨hA x hx.1 y hy.1 hz, ?_⟩
  exact lt_of_lt_of_le hx.2 hz.1

private theorem curvatureLegSublevelAux
    (D : Trial) (P : Level → ℝ) (A : Set Level) (η b : ℝ)
    (hη : 0 < η) (hb : 0 < b)
    (hP : BddAbove (range fun p => |P p|))
    (hAmeas : MeasurableSet A) (hAint : IsIntervalPart A)
    (hquad : ∀ x ∈ A, ∀ y ∈ A, x ≤ y →
      (3*b/8)*((y : ℝ)-(x : ℝ))^2 ≤ |scalarDisplacement D y - scalarDisplacement D x|) :
    (∀ x ∈ variationLegBalanceHull D P A η, ∀ y ∈ variationLegBalanceHull D P A η,
      |(x : ℝ) - (y : ℝ)| ≤
        Real.sqrt (8*(2*η + scalarPrimitiveOscillation P A)/(3*b))) ∧
    (∀ p ∈ A \ variationLegBalanceHull D P A η,
      η < |scalarDisplacement D p - P p|) ∧
    ∃ L R : Set Level, L ∪ R = A \ variationLegBalanceHull D P A η ∧ Disjoint L R ∧
      MeasurableSet L ∧ MeasurableSet R ∧ IsIntervalPart L ∧ IsIntervalPart R := by
  let S : Set Level := {p | p ∈ A ∧ |scalarDisplacement D p - P p| ≤ η}
  let oscSet : Set ℝ := {0} ∪ {r | ∃ x ∈ A, ∃ y ∈ A, r = |P x - P y|}
  let osc : ℝ := sSup oscSet
  let K : ℝ := Real.sqrt (8*(2*η + osc)/(3*b))
  have hoscBdd : BddAbove oscSet := by
    rcases hP with ⟨M, hM⟩
    refine ⟨max 0 (2*M), ?_⟩
    intro r hr
    rcases hr with hr | hr
    · rw [hr]
      exact le_max_left _ _
    · rcases hr with ⟨x, hx, y, hy, rfl⟩
      have hMx : |P x| ≤ M := hM ⟨x, rfl⟩
      have hMy : |P y| ≤ M := hM ⟨y, rfl⟩
      calc
        |P x - P y| ≤ |P x| + |P y| := abs_sub _ _
        _ ≤ M + M := add_le_add hMx hMy
        _ = 2*M := by ring
        _ ≤ max 0 (2*M) := le_max_right _ _
  have hosc_nonneg : 0 ≤ osc := by
    dsimp [osc]
    exact le_csSup hoscBdd (Or.inl rfl)
  have hosc_pair : ∀ x ∈ A, ∀ y ∈ A, |P x - P y| ≤ osc := by
    intro x hx y hy
    dsimp [osc]
    apply le_csSup hoscBdd
    exact Or.inr ⟨x, hx, y, hy, rfl⟩
  have hSbound : ∀ x ∈ S, ∀ y ∈ S, |(x : ℝ) - (y : ℝ)| ≤ K := by
    intro x hx y hy
    have hxy : x ≤ y ∨ y ≤ x := le_total x y
    rcases hxy with hxy | hyx
    · have hq := hquad x hx.1 y hy.1 hxy
      have hdisp : |scalarDisplacement D y - scalarDisplacement D x| ≤ 2*η + osc := by
        calc
          |scalarDisplacement D y - scalarDisplacement D x| =
              |(scalarDisplacement D y - P y) - (scalarDisplacement D x - P x) + (P y - P x)| := by ring_nf
          _ ≤ |(scalarDisplacement D y - P y) - (scalarDisplacement D x - P x)| + |P y - P x| := abs_add_le _ _
          _ ≤ |scalarDisplacement D y - P y| + |scalarDisplacement D x - P x| + |P y - P x| := by
            have ht := abs_sub_le (scalarDisplacement D y - P y) 0
              (scalarDisplacement D x - P x)
            have ht' : |(scalarDisplacement D y - P y) - (scalarDisplacement D x - P x)| ≤
                |scalarDisplacement D y - P y| + |scalarDisplacement D x - P x| := by
              calc
                _ ≤ |(scalarDisplacement D y - P y) - 0| +
                    |0 - (scalarDisplacement D x - P x)| := ht
                _ = _ := by rw [sub_zero, zero_sub, abs_neg]
            nlinarith [ht']
          _ ≤ η + η + osc := by
            exact add_le_add (add_le_add hy.2 hx.2) (hosc_pair y hy.1 x hx.1)
          _ = 2*η + osc := by ring
      have hdist2 : ((y : ℝ) - (x : ℝ))^2 ≤ 8*(2*η + osc)/(3*b) := by
        have hb' : 0 < 3*b := by positivity
        have hmul : 3*b * ((y : ℝ) - (x : ℝ))^2 ≤ 8*(2*η+osc) := by
          calc
            3*b * ((y : ℝ) - (x : ℝ))^2 = 8*((3*b/8)*((y : ℝ)-(x : ℝ))^2) := by ring
            _ ≤ 8*|scalarDisplacement D y - scalarDisplacement D x| :=
              mul_le_mul_of_nonneg_left hq (by norm_num)
            _ ≤ 8*(2*η+osc) := mul_le_mul_of_nonneg_left hdisp (by norm_num)
        exact (le_div_iff₀ hb').2 (by nlinarith [hmul])
      have hdist : 0 ≤ (y : ℝ) - (x : ℝ) := sub_nonneg.mpr (by exact_mod_cast hxy)
      have hsqrt : (y : ℝ) - (x : ℝ) ≤ K := by
        dsimp [K]
        exact Real.le_sqrt_of_sq_le hdist2
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hxy))]
      nlinarith [hsqrt]
    · have hq := hquad y hy.1 x hx.1 hyx
      have hdisp : |scalarDisplacement D x - scalarDisplacement D y| ≤ 2*η + osc := by
        calc
          |scalarDisplacement D x - scalarDisplacement D y| =
              |(scalarDisplacement D x - P x) - (scalarDisplacement D y - P y) + (P x - P y)| := by ring_nf
          _ ≤ |(scalarDisplacement D x - P x) - (scalarDisplacement D y - P y)| + |P x - P y| := abs_add_le _ _
          _ ≤ |scalarDisplacement D x - P x| + |scalarDisplacement D y - P y| + |P x - P y| := by
            have ht := abs_sub_le (scalarDisplacement D x - P x) 0
              (scalarDisplacement D y - P y)
            have ht' : |(scalarDisplacement D x - P x) - (scalarDisplacement D y - P y)| ≤
                |scalarDisplacement D x - P x| + |scalarDisplacement D y - P y| := by
              calc
                _ ≤ |(scalarDisplacement D x - P x) - 0| +
                    |0 - (scalarDisplacement D y - P y)| := ht
                _ = _ := by rw [sub_zero, zero_sub, abs_neg]
            nlinarith [ht']
          _ ≤ η + η + osc := by
            exact add_le_add (add_le_add hx.2 hy.2) (hosc_pair x hx.1 y hy.1)
          _ = 2*η + osc := by ring
      have hdist2 : ((x : ℝ) - (y : ℝ))^2 ≤ 8*(2*η + osc)/(3*b) := by
        have hb' : 0 < 3*b := by positivity
        have hmul : 3*b * ((x : ℝ) - (y : ℝ))^2 ≤ 8*(2*η+osc) := by
          calc
            3*b * ((x : ℝ) - (y : ℝ))^2 = 8*((3*b/8)*((x : ℝ)-(y : ℝ))^2) := by ring
            _ ≤ 8*|scalarDisplacement D x - scalarDisplacement D y| :=
              mul_le_mul_of_nonneg_left hq (by norm_num)
            _ ≤ 8*(2*η+osc) := mul_le_mul_of_nonneg_left hdisp (by norm_num)
        exact (le_div_iff₀ hb').2 (by nlinarith [hmul])
      have hdist : 0 ≤ (x : ℝ) - (y : ℝ) := sub_nonneg.mpr (by exact_mod_cast hyx)
      have hsqrt : (x : ℝ) - (y : ℝ) ≤ K := by
        dsimp [K]
        exact Real.le_sqrt_of_sq_le hdist2
      rw [abs_of_nonneg hdist]
      exact hsqrt
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hdiam : S.Nonempty → (sSup ((fun p : Level => (p : ℝ)) '' S) -
      sInf ((fun p : Level => (p : ℝ)) '' S)) ≤ K := by
    intro hSne
    let T : Set ℝ := (fun p : Level => (p : ℝ)) '' S
    have hTne : T.Nonempty := by
      rcases hSne with ⟨s, hs⟩
      exact ⟨(s : ℝ), ⟨s, hs, rfl⟩⟩
    have hpairT : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ K := by
      intro x hx y hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨c, hc, rfl⟩
      exact hSbound a ha c hc
    have hupper : ∀ x ∈ T, x ≤ sInf T + K := by
      intro x hx
      have hlower : x-K ≤ sInf T := by
        apply le_csInf hTne
        intro y hy
        have h := hpairT x hx y hy
        rw [abs_le] at h
        linarith
      linarith
    have hsup : sSup T ≤ sInf T + K := csSup_le hTne hupper
    linarith
  have hBdiam : ∀ x ∈ variationLegBalanceHull D P A η,
      ∀ y ∈ variationLegBalanceHull D P A η, |(x : ℝ)-(y : ℝ)| ≤ K := by
    intro x hx y hy
    by_cases hS : S = ∅
    · have : variationLegBalanceHull D P A η = ∅ := by
        simp [variationLegBalanceHull, S, hS]
      simp [this] at hx
    · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
      have hx' : x ∈ Icc (sInf S) (sSup S) := by
        simpa [variationLegBalanceHull, S, hS] using hx
      have hy' : y ∈ Icc (sInf S) (sSup S) := by
        simpa [variationLegBalanceHull, S, hS] using hy
      have hcInf : ((sInf S : Level) : ℝ) = sInf ((fun p : Level => (p : ℝ)) '' S) :=
        Set.Icc.coe_sInf (by norm_num : (0:ℝ) ≤ 1) hSne
      have hcSup : ((sSup S : Level) : ℝ) = sSup ((fun p : Level => (p : ℝ)) '' S) :=
        Set.Icc.coe_sSup (by norm_num : (0:ℝ) ≤ 1) hSne
      have hgap := hdiam hSne
      have hxlo : sInf ((fun p : Level => (p : ℝ)) '' S) ≤ (x : ℝ) := by
        calc
          sInf ((fun p : Level => (p : ℝ)) '' S) = ((sInf S : Level) : ℝ) := hcInf.symm
          _ ≤ (x : ℝ) := by exact_mod_cast hx'.1
      have hxhi : (x : ℝ) ≤ sSup ((fun p : Level => (p : ℝ)) '' S) := by
        calc
          (x : ℝ) ≤ ((sSup S : Level) : ℝ) := by exact_mod_cast hx'.2
          _ = sSup ((fun p : Level => (p : ℝ)) '' S) := hcSup
      have hylo : sInf ((fun p : Level => (p : ℝ)) '' S) ≤ (y : ℝ) := by
        calc
          sInf ((fun p : Level => (p : ℝ)) '' S) = ((sInf S : Level) : ℝ) := hcInf.symm
          _ ≤ (y : ℝ) := by exact_mod_cast hy'.1
      have hyhi : (y : ℝ) ≤ sSup ((fun p : Level => (p : ℝ)) '' S) := by
        calc
          (y : ℝ) ≤ ((sSup S : Level) : ℝ) := by exact_mod_cast hy'.2
          _ = sSup ((fun p : Level => (p : ℝ)) '' S) := hcSup
      rw [abs_le]
      constructor <;> linarith
  have houtside : ∀ p ∈ A \ variationLegBalanceHull D P A η,
      η < |scalarDisplacement D p - P p| := by
    intro p hp
    by_contra hn
    have hsmall : |scalarDisplacement D p - P p| ≤ η := le_of_not_gt hn
    have hpS : p ∈ S := ⟨hp.1, hsmall⟩
    have hpB : p ∈ variationLegBalanceHull D P A η := by
      by_cases hS : S = ∅
      · exact False.elim ((Set.nonempty_iff_ne_empty.mp ⟨p, hpS⟩) hS)
      · have : p ∈ Icc (sInf S) (sSup S) := subset_Icc_csInf_csSup (OrderBot.bddBelow S) (OrderTop.bddAbove S) hpS
        simpa [variationLegBalanceHull, S, hS] using this
    exact hp.2 hpB
  refine ⟨?_, houtside, ?_⟩
  · intro x hx y hy
    change |(x : ℝ) - (y : ℝ)| ≤ K
    exact hBdiam x hx y hy
  by_cases hS : S = ∅
  · refine ⟨A, ∅, ?_, ?_, hAmeas, by simp, hAint, ?_⟩
    · ext p
      simp [variationLegBalanceHull, S, hS]
    · exact Set.disjoint_left.mpr (by intro p hp hfalse; exact hfalse)
    · intro x hx
      cases hx
  · let lo : Level := sInf S
    let hi : Level := sSup S
    let L : Set Level := A ∩ Iio lo
    let R : Set Level := A ∩ Ioi hi
    have hlohi : lo ≤ hi := csInf_le_csSup (Set.nonempty_iff_ne_empty.mpr hS)
    refine ⟨L, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext p
      constructor
      · intro hp
        rcases hp with hp | hp
        · refine ⟨hp.1, ?_⟩
          intro hpB
          have hpIcc : p ∈ Icc lo hi := by
            simpa [variationLegBalanceHull, S, hS, lo, hi] using hpB
          exact (not_le_of_gt hp.2) hpIcc.1
        · refine ⟨hp.1, ?_⟩
          intro hpB
          have hpIcc : p ∈ Icc lo hi := by
            simpa [variationLegBalanceHull, S, hS, lo, hi] using hpB
          exact (not_le_of_gt hp.2) hpIcc.2
      · intro hp
        have hpA : p ∈ A := hp.1
        have hpnot : p ∉ Icc lo hi := by simpa [variationLegBalanceHull, S, hS, lo, hi] using hp.2
        have hpnot' : ¬ (lo ≤ p ∧ p ≤ hi) := by simpa [mem_Icc] using hpnot
        by_cases hlt : p < lo
        · exact Or.inl ⟨hpA, hlt⟩
        · have hle : lo ≤ p := le_of_not_gt hlt
          have hgt : hi < p := lt_of_not_ge (fun hlehi => hpnot' ⟨hle, hlehi⟩)
          exact Or.inr ⟨hpA, hgt⟩
    · refine Set.disjoint_left.mpr ?_
      intro p hpL hpR
      exact (not_lt_of_ge hlohi) (lt_trans hpR.2 hpL.2)
    · exact hAmeas.inter measurableSet_Iio
    · exact hAmeas.inter measurableSet_Ioi
    · exact intervalPart_inter_Iio hAint lo
    · exact intervalPart_inter_Ioi hAint hi

public theorem W.K_IV_5_3a_d17556354b24.main : CurvatureCutsLegSublevelStatement := by
  intro D P cell b η hb hη hP hleg sign
  let A := variationLeg D cell sign
  have hmem : A ∈ ({variationLeg D cell false, variationLeg D cell true} : Set (Set Level)) := by
    by_cases hs : sign
    · simp [A, hs]
    · simp [A, hs]
  have hdata := hleg.2.2.1 A hmem
  rcases hdata with ⟨hAmeas, hAint, hquad⟩
  exact curvatureLegSublevelAux D P A η b hη hb hP hAmeas hAint hquad

end SKUpper
