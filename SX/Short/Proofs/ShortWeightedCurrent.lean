module
public import SX.Short.Statements.Mixed

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper
open QuantitativePaper
open UpperFlank BudgetScale Heat Heat.Sites Heat.MarkedNames Cavity History
open Energy Moving
open scoped Classical ENNReal

private theorem shortWeightedEnergy_of_thermal
    {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (fr : ShortFrame x) (_w : Word)
    (_k : ℕ) {p : Z → Level} {H : Z → Path.Point x.D → ℝ} {C : ℝ}
    (hH : ∀ᵐ z ∂u.χ, MemLp (H z) ⊤ (Path.law x.D))
    (hHnn : ∀ z ω, 0 ≤ H z ω)
    (hT : Energy.WordThermalPrice x.D u.χ p H C) :
    Moving.Majorant u.χ
      (fun z => ∫ ω, H z ω *
        (Energy.V x.D (p z) ω + 2 * Path.covarianceForm x.D (p z)
          (Path.x x.D (p z) ω) ω) ∂Path.law x.D) (3 * C) := by
  have hV : Moving.Majorant u.χ
      (fun z => ∫ ω, H z ω * Energy.V x.D (p z) ω ∂Path.law x.D) C := by
    have heq : (fun z => ∫ ω, |H z ω| * Energy.V x.D (p z) ω ∂Path.law x.D) =
        fun z => ∫ ω, H z ω * Energy.V x.D (p z) ω ∂Path.law x.D := by
      funext z
      congr 1
      funext ω
      rw [abs_of_nonneg (hHnn z ω)]
    rw [← heq]
    exact hT.transverse
  have hJ : Moving.Majorant u.χ
      (fun z => ∫ ω, H z ω * Path.covarianceForm x.D (p z)
        (Path.x x.D (p z) ω) ω ∂Path.law x.D) C := by
    have heq : (fun z => ∫ ω, |H z ω| * Path.covarianceForm x.D (p z)
        (Path.x x.D (p z) ω) ω ∂Path.law x.D) =
        fun z => ∫ ω, H z ω * Path.covarianceForm x.D (p z)
          (Path.x x.D (p z) ω) ω ∂Path.law x.D := by
      funext z
      congr 1
      funext ω
      rw [abs_of_nonneg (hHnn z ω)]
    rw [← heq]
    exact hT.longitudinal
  have hN : 2 ≤ x.D.N := by
    rw [fr.size]
    have hm := fr.hm
    omega
  have hDraw := Energy.weightedDrawThermal_majorant x.D hN fr.ht.1 p H hH hV hJ
  have heq : (fun z => ∫ ω, H z ω * Energy.drawThermal x.D (p z) ω ∂Path.law x.D) =
      fun z => ∫ ω, H z ω *
        (Energy.V x.D (p z) ω + 2 * Path.covarianceForm x.D (p z)
          (Path.x x.D (p z) ω) ω) ∂Path.law x.D := by
    funext z
    apply integral_congr_ae
    filter_upwards [Energy.drawThermal_eq x.D hN fr.ht.1 (p z)] with ω hω
    rw [hω]
  rw [← heq]
  simpa only [show C + 2 * C = 3 * C by ring] using hDraw

private theorem shortSideSquare_memLp
    {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : Word) (_fr : ShortFrame x)
    (b : Bool) (G : Z → JointTest (u.len w) x.D.N) :
    ∀ᵐ z ∂u.χ,
      MemLp (fun ω => jointSideAverage x.D (u.upper w b z) (fun y => (G z y)^2) ω)
        ⊤ (Path.law x.D) := by
  refine Filter.Eventually.of_forall fun z => ?_
  let S := Heat.Placement.comb (jointPast (u.upper w b z).1)
  obtain ⟨C, hC0, hC⟩ := Heat.Sites.finite_bound (fun y => (G z y)^2)
  have hbound : ∀ y, ‖(G z y)^2‖ ≤ C := by
    intro y
    have hcy := hC y
    rw [abs_of_nonneg (sq_nonneg (G z y))] at hcy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (G z y))]
    exact hcy
  change MemLp (Heat.Sites.rawPrefixRead x.D S (fun y => (G z y)^2)) ⊤ (Path.law x.D)
  exact Heat.Sites.rawPrefixRead_memLp_top x.D S (fun y => (G z y)^2) hbound

private theorem shortEnergyBound_of_growth
    {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (inp : ShortInputs) (u : ShortRun x Z) (hu : u.Valid)
    (fr : ShortFrame x) (w : Word) (a k₀ : ℕ) (hw : w.length ≤ x.d)
    (hLocal : u.Local fr w a)
    (hGrowth : ShortGrowthThermalAt x.D u.ζ u.χ u.o u.q w.length 2 (2*a) k₀) :
    ∀ b : Bool, Moving.Majorant u.χ
      (fun z => shortEnergy x.D (u.upper w b z) (u.centered fr w z))
      (3 * Sides.price w.length k₀ * x.A^13 / x.M) := by
  let _ := hu.finite
  let _ := hu.listFinite
  rcases hLocal with ⟨hMarks, hStage, hLaw, hMeas, hTwig, hMom⟩
  dsimp [ShortRun.Marks] at hMarks
  dsimp [ShortRun.Stage] at hStage
  rcases hMarks with ⟨hActiveOffsets, hActiveLast, _, _, hMarksAE⟩
  rcases hStage with ⟨_, _, hStageAE⟩
  obtain ⟨b₀, hCaps⟩ := hu.caps
  rcases x.geometry with ⟨hFloor, hClock, hTransport, hTrim, hDensity, hRestrict,
    hBand, hTail⟩
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hrle : x.r ≤ 1 := radius_le x.D.positiveSize
  have hspan : UpperFlank.upperTotalSpan x.r x.A u.j w.length ≤ x.r^(199/200:ℝ) :=
    (hTail u.j hCaps.index).2 w.length (by
      change w.length ≤ shortResponseDepth x.D.N
      exact hw) |>.1
  have hpow : x.r^(199/200:ℝ) ≤ Real.sqrt x.r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr hrle (by norm_num)
  have hspanSqrt : UpperFlank.upperTotalSpan x.r x.A u.j w.length ≤ Real.sqrt x.r :=
    hspan.trans hpow
  have hN : 2 ≤ x.D.N := by rw [fr.size]; have := fr.hm; omega
  have hM : 0 < x.M := Energy.clockMass_pos x.D fr.ht.1
  have hA : 1 ≤ x.A := x.one
  have hErrSlots : JointSlotsStatement := inp.err.2.2.1
  have hW : 0 ≤ x.W := by
    show 0 ≤ x.r * x.A^(89/100:ℝ)
    exact mul_nonneg hr.le (Real.rpow_nonneg (by linarith) _)
  intro b
  let m := w.length
  let act : Option ℝ := some (upperChoiceShift x.r x.A m b)
  have hm : m ≤ x.d := hw
  have hShift := upperChoiceShift_mem hr (lt_of_lt_of_le one_pos hA) hw b
  have hSched : ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j := by
    exact ae_of_ae_map hu.growth.rankMeas.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j)).filter_mono
        (ae_mono hu.scheduled))
  have hActiveUpper : rankHistoryActive u.ζ u.o u.χ act := by
    change ∀ᵐ z ∂u.χ,
      u.o z + upperChoiceShift x.r x.A m b ∈ Ioo 0 (u.ζ.real univ)
    filter_upwards [hSched] with z hz
    exact (goodRanks_shift hz).1 _ hShift
  have hcard : (Finset.univ : Finset (Fin (u.len w))).card ≤ m+2 := by
    have hs : u.seed ≤ 2 := by
      unfold ShortRun.seed
      cases u.mixed <;> norm_num
    simp only [Finset.card_univ, Fintype.card_fin]
    dsimp [ShortRun.len, m]
    exact Nat.add_le_add_left hs _
  have hThermal := hGrowth (Name (JointName (u.len w))) (Fin (u.len w)) act hActiveUpper
    (Finset.univ : Finset (Fin (u.len w))) (fun i => u.offsets w i) hcard
    (by intro i hi; exact hActiveOffsets i)
  let S : Z → Spine (Name (JointName (u.len w))) := fun z =>
    Heat.Placement.comb (jointPast (u.upper w b z).1)
  let read (z : Z) (y : Spine.SideOutcome x.D.N (S z)) (o : JointName (u.len w)) :=
    Heat.Spine.readSideName x.D (S z) y (Sum.inl o : Name (JointName (u.len w)))
  let ff : (z : Z) → Path.Point x.D → Spine.SideOutcome x.D.N (S z) → ℝ :=
    fun z _ y => (u.centered fr w z (read z y))^2
  let gg : Fin (u.len w) → (z : Z) → Spine.SideOutcome x.D.N (S z) → ℝ :=
    fun i z y =>
      (overlap x.D.N (read z y (some i,false)) (read z y (some i,true)) -
        expectedSelfOverlap x.D (u.past w z i))/x.W
  have hdist : ∀ i ∈ (Finset.univ : Finset (Fin (u.len w))), ∀ᵐ z ∂u.χ,
      |((rankHistoryMark u.ζ u.o u.q (u.offsets w i) z : Level):ℝ) -
        ((rankHistoryMark u.ζ u.o u.q act z : Level):ℝ)| ≤ Real.sqrt x.r := by
    intro i hi
    filter_upwards [hStageAE, hMarksAE] with z hs hm
    rcases hs with ⟨_, hBaseFalse, hFalseTrue, hGap, _⟩
    rcases hm with ⟨_, _, hPastBase⟩
    have hPB : (u.past w z i:ℝ) ≤ (u.base w z:ℝ) := by exact_mod_cast hPastBase i
    have hBF : (u.base w z:ℝ) < (u.p w.length false z:ℝ) := by exact_mod_cast hBaseFalse
    have hFV : (u.p w.length false z:ℝ) < (u.p w.length true z:ℝ) := by exact_mod_cast hFalseTrue
    have hGapTrue := (hGap i).2
    have hEnd : (u.p w.length b z:ℝ) ≤ (u.p w.length true z:ℝ) := by
      cases b
      · exact le_of_lt hFV
      · exact le_rfl
    have hEndPast : (u.p w.length b z:ℝ) - (u.past w z i:ℝ) ≤
        (u.p w.length true z:ℝ) - (u.past w z i:ℝ) := by linarith
    have hPastEnd : (u.past w z i:ℝ) ≤ (u.p w.length b z:ℝ) := by
      cases b
      · exact le_trans hPB (le_of_lt hBF)
      · exact le_trans hPB (lt_trans hBF hFV).le
    have hGap' : (u.p w.length true z:ℝ) - (u.past w z i:ℝ) ≤
        UpperFlank.upperTotalSpan x.r x.A u.j w.length := hGapTrue
    rw [show rankHistoryMark u.ζ u.o u.q (u.offsets w i) z = u.past w z i by rfl,
      show rankHistoryMark u.ζ u.o u.q act z = u.p w.length b z by rfl]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hPastEnd)]
    exact (hEndPast.trans (hGap'.trans hspanSqrt))
  have hF : ∀ᵐ z ∂u.χ, ∀ᵐ ω ∂Path.law x.D, ∀ y,
      |ff z ω y| ≤ Sides.price m (2*a) *
        ∏ i ∈ (Finset.univ : Finset (Fin (u.len w))), (1+|gg i z y|)^2 := by
    filter_upwards [hTwig] with z hz
    have hpoint := hz.2.1
    exact Filter.Eventually.of_forall fun ω y => by
      let v := u.centered fr w z (read z y)
      let prod := ∏ i : Fin (u.len w), (1 + |gg i z y|)
      have hb : |v| ≤ (2:ℝ)^(a*(m+1)^2) * ∏ j : Fin (u.len w),
          (1 + |overlap x.D.N (read z y (some j,false)) (read z y (some j,true)) -
            expectedSelfOverlap x.D (u.past w z j)| / x.W) := hpoint (read z y)
      have hprodEq : (∏ j : Fin (u.len w),
          (1 + |overlap x.D.N (read z y (some j,false)) (read z y (some j,true)) -
            expectedSelfOverlap x.D (u.past w z j)| / x.W)) = prod := by
        refine Finset.prod_congr rfl fun i _ => ?_
        show _ = 1 + |(overlap x.D.N (read z y (some i,false)) (read z y (some i,true)) -
            expectedSelfOverlap x.D (u.past w z i)) / x.W|
        rw [abs_div, abs_of_nonneg hW]
      have hb' : |v| ≤ (2:ℝ)^(a*(m+1)^2)*prod := hprodEq ▸ hb
      have hsquare : |v|^2 ≤ ((2:ℝ)^(a*(m+1)^2)*prod)^2 :=
        (pow_le_pow_left₀ (abs_nonneg v) hb' 2)
      have heq : ((2:ℝ)^(a*(m+1)^2)*prod)^2 =
          Sides.price m (2*a) * ∏ i ∈ (Finset.univ : Finset (Fin (u.len w))),
            (1+|gg i z y|)^2 := by
        unfold Sides.price
        rw [mul_pow, Finset.prod_pow, ← pow_mul]
        congr 2
        ring
      calc
        |ff z ω y| = |v|^2 := by simp [ff, v, abs_of_nonneg (sq_nonneg v)]
        _ ≤ ((2:ℝ)^(a*(m+1)^2)*prod)^2 := hsquare
        _ = Sides.price m (2*a) * ∏ i ∈ (Finset.univ : Finset (Fin (u.len w))),
              (1+|gg i z y|)^2 := heq
  have hSites : ∀ i ∈ (Finset.univ : Finset (Fin (u.len w))), ∀ᵐ z ∂u.χ,
      ∃ c : Spine.SidePairSlot
          (rankHistoryMark u.ζ u.o u.q act z)
          (rankHistoryMark u.ζ u.o u.q (u.offsets w i) z) (S z),
        gg i z = c.charge x.D x.W := by
    intro i hi
    filter_upwards [hStageAE] with z hz
    rcases hz with ⟨_, _, _, _, _, _, _, hdomains⟩
    have hdomain : u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) := hdomains b
    obtain ⟨_, hslot⟩ := hErrSlots x.D (u.len w) (u.upper w b z) hdomain
    obtain ⟨c, hleft, hright, hcharge⟩ := hslot i
    refine ⟨c, ?_⟩
    funext y
    exact (hcharge x.W y).symm
  have hT := hThermal S ff gg hdist hF hSites
  let H : Z → Path.Point x.D → ℝ := fun z ω =>
    jointSideAverage x.D (u.upper w b z) (fun y => (u.centered fr w z y)^2) ω
  have hHnn : ∀ z ω, 0 ≤ H z ω := by
    intro z ω
    unfold H jointSideAverage
    exact integral_nonneg fun y => sq_nonneg _
  have hHmem := shortSideSquare_memLp u w fr b (fun z y => u.centered fr w z y)
  have hThermal' : Energy.WordThermalPrice x.D u.χ (u.p w.length b) H
      (Sides.price w.length k₀*x.A^13/x.M) := by
    exact hT
  have hEnergy := shortWeightedEnergy_of_thermal u fr w k₀ hHmem hHnn hThermal'
  have hEnergy' : Moving.Majorant u.χ
      (fun z => shortEnergy x.D (u.upper w b z) (u.centered fr w z))
      (3 * Sides.price w.length k₀ * x.A^13 / x.M) := by
    have h3 : 3 * (Sides.price w.length k₀ * x.A^13 / x.M) =
        3 * Sides.price w.length k₀ * x.A^13 / x.M := by ring
    rw [h3] at hEnergy
    exact hEnergy
  exact hEnergy'

public theorem ShortWeightedCurrent : SKSharp.ShortWeightedCurrentStatement := by
  intro inp
  unfold SKSharp.ShortThen
  intro Z inst s a
  have hGrowth := inp.growth inp.exp inp.err Z (β := s.β) s.beta s.K s.B 2 (2*a)
    s.top s.C s.Cw s.Q s.Cv s.interior s.c s.cw s.q s.cv
  obtain ⟨k₀, hGrowth⟩ := hGrowth
  unfold SKSharp.ShortBandFamily at hGrowth
  filter_upwards [Filter.eventually_ge_atTop (k₀+2)] with k hk
  filter_upwards [hGrowth] with n hn
  intro x hkA u hu fr w hw hLocal
  have hCase := hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty x.controls x.delta
    (by simpa [ShortCase.A, ShortCase.D, atProfile] using x.geometry.1)
    (by simpa [ShortCase.A, ShortCase.D, atProfile, x.time.1] using x.cap)
    (by simpa [ShortCase.A, ShortCase.D, atProfile, x.time.1] using x.poly)
    x.i (by simpa [ShortCase.A, ShortCase.D, atProfile, x.time.1] using x.high)
    x.band x.near x.U x.coarse x.geometry
  obtain ⟨b₀, hCaps⟩ := hu.caps
  let _ := hu.finite
  let _ := hu.listFinite
  have hThermal := hCase u.ζ hCaps.sub u.χ u.o u.q hu.growth w.length
    (by
      have hwd : w.length ≤ shortResponseDepth n + 1 := by
        have := hw
        simpa [ShortCase.d, ShortCase.D, atProfile, x.time.1] using Nat.le_succ_of_le this
      simpa [ShortCase.d, ShortCase.D, atProfile, x.time.1] using hwd)
  have hGrowthAt := hThermal.1
  have hMajor := shortEnergyBound_of_growth inp u hu fr w a k₀ hw hLocal hGrowthAt
  intro b
  have hM : 0 < x.M := Energy.clockMass_pos x.D fr.ht.1
  have hA : 1 ≤ x.A := x.one
  have hprice : 3 * Sides.price w.length k₀ * x.A^13 / x.M ≤ u.rate w k 20 := by
    have hp : 3 * Sides.price w.length k₀ ≤ Sides.price w.length k := by
      have hpow : 4 * Sides.price w.length k₀ ≤ Sides.price w.length (k₀+2) := by
        unfold Sides.price
        have hexp : 2 ≤ 2*(w.length+1)^2 := by
          have h1 : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          omega
        have hstep : (4:ℝ) ≤ (2:ℝ)^(2*(w.length+1)^2) := by
          calc
            4 = (2:ℝ)^2 := by norm_num
            _ ≤ (2:ℝ)^(2*(w.length+1)^2) :=
              pow_le_pow_right₀ (by norm_num) hexp
        rw [show (k₀+2)*(w.length+1)^2 =
          k₀*(w.length+1)^2 + 2*(w.length+1)^2 by ring, pow_add]
        have hpowbase : 0 ≤ (2:ℝ)^(k₀*(w.length+1)^2) := by positivity
        nlinarith
      calc
        3 * Sides.price w.length k₀ ≤ 4 * Sides.price w.length k₀ := by
          nlinarith [Sides.price_pos w.length k₀]
        _ ≤ Sides.price w.length (k₀+2) := hpow
        _ ≤ Sides.price w.length k :=
          Energy.price_mono_depth w.length (show k₀+2 ≤ k by omega)
    have hA13 : x.A^13 ≤ x.A^20 := by
      exact pow_le_pow_right₀ hA (by omega)
    have hJ : 1 ≤ (u.j:ℝ)+1 := by
      exact_mod_cast (show 1 ≤ u.j + 1 by omega)
    have hJpow : 1 ≤ ((u.j:ℝ)+1)^120 := one_le_pow₀ hJ
    have hbase : 3 * Sides.price w.length k₀ * x.A^13 / x.M ≤
        Sides.price w.length k * x.A^13 / x.M := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by positivity)) hM.le
    calc
      3 * Sides.price w.length k₀ * x.A^13 / x.M ≤
          Sides.price w.length k * x.A^13 / x.M := hbase
      _ ≤ Sides.price w.length k * x.A^20 / x.M := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hA13 (Sides.price_pos _ _).le
        · exact hM.le
      _ ≤ Sides.price w.length k * ((u.j:ℝ)+1)^120 * x.A^20 / x.M := by
        apply div_le_div_of_nonneg_right ?_ hM.le
        have hcoeff : 0 ≤ Sides.price w.length k * x.A^20 :=
          mul_nonneg (Sides.price_pos _ _).le (pow_nonneg (by linarith) _)
        calc
          Sides.price w.length k * x.A^20 ≤
              ((u.j:ℝ)+1)^120 * (Sides.price w.length k * x.A^20) :=
            by
              calc
                Sides.price w.length k * x.A^20 =
                    (Sides.price w.length k * x.A^20) * 1 := by ring
                _ ≤ (Sides.price w.length k * x.A^20) * ((u.j:ℝ)+1)^120 :=
                  mul_le_mul_of_nonneg_left hJpow hcoeff
                _ = ((u.j:ℝ)+1)^120 * (Sides.price w.length k * x.A^20) := by ring
          _ = Sides.price w.length k * ((u.j:ℝ)+1)^120 * x.A^20 := by ring
  have hMajor' := (hMajor b).enlarge hprice
  simpa [shortEnergyRule, ShortRun.rate, Sides.price] using hMajor'

end SKSharp.Short.Proofs
