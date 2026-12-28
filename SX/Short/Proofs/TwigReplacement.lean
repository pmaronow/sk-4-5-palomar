module
public import SX.Short.Statements.TwigOrdered
public import UQCutoff
public import UQClipExterior
public import UQExteriorPocket
public import SitesScalar
public import KCompactTwigIntegrate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical InnerProductSpace

namespace SKSharp.Short.Proofs

open SKSharp.Twig SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites
open SKSharp.Heat.CompactShape SKSharp.UpperFlank SKSharp.Path SKSharp.BudgetScale

private theorem spinSign_abs_le (x : Bool) : |Paper.spinSign x| ≤ 1 := by
  cases x <;> norm_num [Paper.spinSign]

private theorem pair_abs_le {l : ℕ} (a c : JointName l) (σ : JointName l → Bool) :
    |pair a c σ| ≤ 1 := by
  unfold pair
  rw [abs_mul]
  have h1 := spinSign_abs_le (σ a)
  have h2 := spinSign_abs_le (σ c)
  nlinarith [abs_nonneg (Paper.spinSign (σ a)), abs_nonneg (Paper.spinSign (σ c))]

private theorem ite_cm {E X : Type} [MeasurableSpace E] (P : Prop) [Decidable P]
    (U : E → CompactTree X) (hU : CompactTree.ClockMeasurable U) (T0 : CompactTree X) :
    CompactTree.ClockMeasurable (fun e => if P then U e else T0) := by
  by_cases h : P
  · simpa [h] using hU
  · simpa [h] using CompactTree.ClockMeasurable.const (E := E) T0

private theorem foldr_cm {E X : Type} [MeasurableSpace E] {l : ℕ} (τ : E → Fin l → Level)
    (hτ : ∀ i, Measurable fun e => τ e i)
    (c : Fin l → Bool → E → CompactTree X) (hc : ∀ i d, CompactTree.ClockMeasurable (c i d))
    {base : E → CompactTree X} (hb : CompactTree.ClockMeasurable base) (ks : List (Fin l)) :
    CompactTree.ClockMeasurable (fun e => ks.foldr
      (fun i T => CompactTree.fork (τ e i) (CompactForest.cons (c i false e)
        (CompactForest.cons (c i true e) (CompactForest.cons T CompactForest.nil)))) (base e)) := by
  induction ks with
  | nil => exact hb
  | cons i ks ih =>
    exact CompactTree.ClockMeasurable.fork (hτ i)
      (CompactForest.ClockMeasurable.cons (hc i false)
        (CompactForest.ClockMeasurable.cons (hc i true)
          (CompactForest.ClockMeasurable.cons ih
            (CompactForest.ClockMeasurable.const CompactForest.nil))) )

private theorem shortTwig_cm {E : Type} [MeasurableSpace E] {l : ℕ}
    (τ : E → Fin l → Level) (hτ : ∀ i, Measurable fun e => τ e i) (slot : Fin l) (side : Bool)
    {U L R : E → CompactTree (Name (JointName l))} (hU : CompactTree.ClockMeasurable U)
    (p : E → Level) (hp : Measurable p) (hL : CompactTree.ClockMeasurable L) (hR : CompactTree.ClockMeasurable R) :
    CompactTree.ClockMeasurable (fun e => shortTwigTree (τ e) slot side (U e) (p e) (L e) (R e)) := by
  have hc : ∀ (i : Fin l) (d : Bool), CompactTree.ClockMeasurable
      (fun e => if i = slot ∧ d = side then U e else CompactTree.twig (.inl (some i,d))) :=
    fun i d => ite_cm _ U hU _
  have hb := CompactTree.ClockMeasurable.fork hp
    (CompactForest.ClockMeasurable.cons hL
      (CompactForest.ClockMeasurable.cons hR (CompactForest.ClockMeasurable.const CompactForest.nil)))
  exact foldr_cm τ hτ (fun i d e => if i = slot ∧ d = side then U e
    else CompactTree.twig (.inl (some i,d))) hc hb (List.finRange l)

private theorem tt_cm {E E' X : Type} [MeasurableSpace E] [MeasurableSpace E']
    {F : E' → CompactTree X → ℝ} (hF : TreeTestMeasurable F) {g : E → E'} (hg : Measurable g)
    {f : E → CompactTree X} (hf : CompactTree.ClockMeasurable f) :
    Measurable (fun e => F (g e) (f e)) := by
  obtain ⟨S,q,hq,he⟩ := hf
  have h : (fun e => F (g e) (f e)) =
      (fun z : E' × clocks S => F z.1 (CompactShape.realize S z.2)) ∘ (fun e => (g e,q e)) := by
    funext e
    simp only [Function.comp_apply, he e]
  rw [h]
  exact (hF S).comp (hg.prodMk hq)

private theorem nested_meas {E X : Type} [MeasurableSpace E] (w : CompactWeights) [SFinite w.free]
    (hL : Measurable w.left) (hR : Measurable w.right) (x1 x2 : X)
    (T1 T2 : CompactTree X) {s : E → ClockLevel} (hs : Measurable s)
    {F : E → CompactTree X → CompactTree X → ℝ}
    (hF : ∀ t1 t2 : CompactShape X,
      Measurable (fun p : E × clocks t1 × clocks t2 =>
        F p.1 (CompactShape.realize t1 p.2.1) (CompactShape.realize t2 p.2.2))) :
    Measurable (fun e => T1.choose w x1 (s e)
      (fun L => T2.choose w x2 (s e) (fun R => F e L R))) := by
  have hin : TreeTestMeasurable (fun (e : E) (L : CompactTree X) =>
      T2.choose w x2 (s e) (fun R => F e L R)) := by
    intro tL
    have hTT : TreeTestMeasurable (fun (p : E × clocks tL) (R : CompactTree X) =>
        F p.1 (CompactShape.realize tL p.2) R) := by
      intro tR
      exact (hF tL tR).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact TreeTestMeasurable.choose_moving hTT w hL hR x2 (hs.comp measurable_fst) T2
  exact TreeTestMeasurable.choose_moving hin w hL hR x1 hs T1

private theorem allCoeff_tree_meas {f : Fixed} (b : Band f) (e : Arm 1)
    (p q : Level) : TreeTestMeasurable (fun (_ : Unit) U => allCoeff b e (p,q) U) := by
  let a : JointName 1 := (none,false)
  let c : JointName 1 := (none,true)
  have hfin : IsFiniteMeasure (freeMeasure b.D) := freeMeasure_finite_reserve b.D
  let w := CompactWeights.ofFree b.D.s (freeMeasure b.D)
  have : IsFiniteMeasure w.free := hfin
  have hL := CompactWeights.ofFree_left_measurable b.D.s (freeMeasure b.D)
  have hR := CompactWeights.ofFree_right_measurable b.D.s (freeMeasure b.D)
  have hSc : TreeTestMeasurable (fun (_ : Unit) (T : CompactTree (Name (JointName 1))) =>
      scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j} T) := by
    intro T
    exact ((scalar_admissible b.site b.D.profile.val (pair a c) (pair_abs_le a c) {e.i,e.j}).meas T)
      |>.comp measurable_snd
  intro T
  let F : Unit × clocks T → CompactTree (Label 1) → CompactTree (Label 1) → ℝ :=
    fun x L R => scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j}
      (shortTwigTree (fun _ => q) e.slot e.side (CompactShape.realize T x.2) p L R)
  have hInner : ∀ T1 T2 : CompactShape (Label 1),
      Measurable (fun x : (Unit × clocks T) × clocks T1 × clocks T2 =>
        F x.1 (CompactShape.realize T1 x.2.1) (CompactShape.realize T2 x.2.2)) := by
    intro T1 T2
    have hTree := shortTwig_cm (E := (Unit × clocks T) × clocks T1 × clocks T2)
      (fun (_ : (Unit × clocks T) × clocks T1 × clocks T2) (_ : Fin 1) => q)
      (fun _ => measurable_const) e.slot e.side
      (U := fun x => CompactShape.realize T x.1.2)
      (L := fun x => CompactShape.realize T1 x.2.1)
      (R := fun x => CompactShape.realize T2 x.2.2)
      ⟨T, fun x => x.1.2, measurable_fst.snd, fun _ => rfl⟩
      (fun _ => p) measurable_const
      ⟨T1, fun x => x.2.1, measurable_snd.fst, fun _ => rfl⟩
      ⟨T2, fun x => x.2.2, measurable_snd.snd, fun _ => rfl⟩
    exact tt_cm hSc (g := fun _ => ()) measurable_const hTree
  have hm := nested_meas w (E := Unit × clocks T) hL hR e.left e.right
      (CompactTree.twig (.inl a)) (CompactTree.twig (.inl c))
      (s := fun _ => p) measurable_const (F := F) hInner
  exact hm

private def MarginScale (f : Fixed) (n : ℕ) : Prop :=
  (ell n)^f.B ≤ (root n)⁻¹ ∧ (root n)^9 ≤ (1:ℝ)/2 ∧
    2*f.Q*(root n)^39 ≤ (1:ℝ)/2

private theorem margin_scales_eventually (f : Fixed) :
    ∀ᶠ n : ℕ in atTop, MarginScale f n := by
  have hpoly := polylog_to_root (A := (1:ℝ)) (by norm_num) f.B
  have hsmall₁ := root_small_multiple (A := (2:ℝ)) (p := 9) (by norm_num : 0 < 9)
  have hsmall₂ := root_small_multiple (A := 4*f.Q) (p := 39) (by omega : 0 < 39)
  filter_upwards [hpoly, hsmall₁, hsmall₂] with n hp hs₁ hs₂
  refine ⟨?_, ?_, ?_⟩
  · simpa using hp
  · linarith
  · linarith

private theorem cutoff_margin_of_scales {f : Fixed} {n : ℕ} {b : Band f}
    (hn : b.n = n) (hA : 1 ≤ b.A) (hPoly : b.A ≤ (ell n)^f.B)
    (hWidth : b.Δ ≤ f.Q*(root n)^40) (hScale : MarginScale f n)
    (hn0 : 0 < n) : b.u+2*b.Δ ≤ b.A^(-(13/25:ℝ)) := by
  have hDN : b.D.N = n := by
    change b.O.N = n
    exact b.node.1.trans hn
  have hr := radius_pos hn0
  have hroot := root_pos hn0
  have hroot1 := root_le hn0
  have hell1 := ell_ge_one hn0
  have hu : b.u = (root n)^10 := by
    change (radius b.D.N)^(1/10:ℝ) = _
    rw [hDN]
    unfold root
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hp' : (ell n)^f.B ≤ (root n)⁻¹ := hScale.1
  have hu' : b.u*(ell n)^f.B ≤ (1:ℝ)/2 := by
    rw [hu]
    calc (root n)^10*(ell n)^f.B ≤ (root n)^10*(root n)⁻¹ :=
          mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = (root n)^9 := by field_simp
      _ ≤ 1/2 := hScale.2.1
  have hΔ' : 2*b.Δ*(ell n)^f.B ≤ (1:ℝ)/2 := by
    calc 2*b.Δ*(ell n)^f.B ≤ 2*(f.Q*(root n)^40)*(ell n)^f.B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth (by norm_num))
            (by positivity)
      _ ≤ 2*f.Q*(root n)^40*(root n)⁻¹ := by
          have := mul_le_mul_of_nonneg_left hp' (show 0 ≤ 2*f.Q*(root n)^40 by
            have := f.hQ; positivity)
          linarith
      _ = 2*f.Q*(root n)^39 := by field_simp
      _ ≤ 1/2 := hScale.2.2
  have hsum : (b.u+2*b.Δ)*(ell n)^f.B ≤ 1 := by
    rw [add_mul]
    linarith only [hu', hΔ']
  have hAexp : b.A^(13/25:ℝ) ≤ (ell n)^f.B := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hA (show (13/25:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    exact h1.trans hPoly
  have hApos : 0 < b.A^(13/25:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hMul : (b.u+2*b.Δ)*b.A^(13/25:ℝ) ≤ 1 := by
    rcases le_or_gt (b.u+2*b.Δ) 0 with hneg | hpos
    · nlinarith
    · calc (b.u+2*b.Δ)*b.A^(13/25:ℝ) ≤ (b.u+2*b.Δ)*(ell n)^f.B :=
            mul_le_mul_of_nonneg_left hAexp hpos.le
        _ ≤ 1 := hsum
  rw [Real.rpow_neg (by linarith)]
  calc b.u+2*b.Δ = (b.u+2*b.Δ)*b.A^(13/25:ℝ)*(b.A^(13/25:ℝ))⁻¹ := by field_simp
    _ ≤ 1*(b.A^(13/25:ℝ))⁻¹ := by gcongr
    _ = (b.A^(13/25:ℝ))⁻¹ := one_mul _

private theorem quiet_cutoff_ordered {X : Type} {q b : Level} (U : CompactTree X)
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

private theorem coefficient_bound {f : Fixed} (b : Band f) (e : Arm 1) (z : PairZ) :
    ∀ U, |allCoeff b e z U| ≤ 4608 := by
  intro U
  let a : JointName 1 := (none,false)
  let c : JointName 1 := (none,true)
  have : IsFiniteMeasure (freeMeasure b.D) := freeMeasure_finite_reserve b.D
  let w := CompactWeights.ofFree b.D.s (freeMeasure b.D)
  have : IsFiniteMeasure w.free := freeMeasure_finite_reserve b.D
  have hS : b.D.s ∈ Icc (0:ℝ) 1 :=
    ⟨b.D.floorRange.1.le,b.D.floorRange.2.trans (by norm_num)⟩
  have hMass : b.D.s+(freeMeasure b.D).real univ ≤ 1 := Sites.freeMass b.D |>.le
  have hw := CompactWeights.ofFree_bounded b.D.s (freeMeasure b.D)
  have hm0 : 0 ≤ (freeMeasure b.D).real univ := measureReal_nonneg
  have hwb : 1+(‖b.D.s‖+(freeMeasure b.D).real univ)+(freeMeasure b.D).real univ ≤ 3 := by
    rw [Real.norm_eq_abs,abs_of_nonneg hS.1]
    linarith [hS.1,hS.2,hMass]
  have hs : ∀ T, |scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j} T| ≤ 512 := by
    intro T
    have h := abs_scalarFactor b.site b.D.profile.val (pair a c) (pair_abs_le a c) {e.i,e.j} T
    have hc : cumulantBound ({e.i,e.j} : Finset ℕ) ≤ 512 := by
      norm_num [cumulantBound, e.distinct]
    exact h.trans hc
  have hsizc : ((CompactTree.twig (Sum.inl c : Label 1)).size : ℝ) = 1 := by
    simp [CompactTree.twig,CompactTree.size]
  have hsiza : ((CompactTree.twig (Sum.inl a : Label 1)).size : ℝ) = 1 := by
    simp [CompactTree.twig,CompactTree.size]
  have hi (L : CompactTree (Label 1)) :
      ‖(CompactTree.twig (Sum.inl c : Label 1)).choose w e.right z.1
        (fun R => scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j}
          (shortTwigTree (fun _ => z.2) e.slot e.side U z.1 L R))‖ ≤ 1536 := by
    have h := CompactTree.choose_bound w hw (C := 512) (by norm_num) e.right z.1
      (CompactTree.twig (Sum.inl c : Label 1))
      (fun R => scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j}
          (shortTwigTree (fun _ => z.2) e.slot e.side U z.1 L R))
      (fun V _ => by rw [Real.norm_eq_abs]; exact hs _)
    refine h.trans ?_
    rw [hsizc]
    nlinarith [hwb]
  have hOuter : ‖(CompactTree.twig (Sum.inl a : Label 1)).choose w e.left z.1
      (fun L => (CompactTree.twig (Sum.inl c : Label 1)).choose w e.right z.1
        (fun R => scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j}
          (shortTwigTree (fun _ => z.2) e.slot e.side U z.1 L R)))‖ ≤ 4608 := by
    have h := CompactTree.choose_bound w hw (C := 1536) (by norm_num) e.left z.1
      (CompactTree.twig (Sum.inl a : Label 1))
      (fun L => (CompactTree.twig (Sum.inl c : Label 1)).choose w e.right z.1
        (fun R => scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j}
          (shortTwigTree (fun _ => z.2) e.slot e.side U z.1 L R)))
      (fun V _ => hi V)
    refine h.trans ?_
    rw [hsiza]
    nlinarith [hwb]
  rw [← Real.norm_eq_abs]
  exact hOuter

private theorem free_atom_zero (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, strict, _⟩ := clock
  have hm : Measurable (varianceMap D) := by
    have h : (varianceMap D) = e := (funext he).symm
    rw [h]
    exact e.continuous.measurable
  have ha := mass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, strict.injective.eq_iff]
  rwa [hs] at ha

private theorem replacement_point {f : Fixed} (b : Band f) (e : Arm 1) (z : PairZ)
    (hCI : ClipIdentity b) (hScale : MarginScale f b.n)
    (hOrder : z.2 < z.1)
    (hWidth : |expectedSelfOverlap b.D z.1-expectedSelfOverlap b.D z.2| ≤ b.H)
    (hClosed : z.2 ∈ closedBand b.D f.top b.A b.v) :
    |frozen b z| ≤ 2*b.H*b.T z.2 ∧
      |ordE b e z-frozen b z*exterior b.D z.2 e (allCoeff b e z)| ≤
        (300000000*f.C)*b.H*((b.u+b.Δ)*b.T z.2+
          Real.sqrt b.R*Real.sqrt (b.T z.2)) := by
  let D := b.D
  let q := z.2
  let p := z.1
  have hGeoA : 16 ≤ b.A := b.geometry.1
  have hClock : VarianceClockGeometry D := b.geometry.2.1
  have hMass : VarianceClockMassTransport D := b.geometry.2.2.1
  have hN : 2 ≤ D.N := by
    have h1 := b.hN
    have h2 := b.hr
    change b.D.N = _ at h1
    change 2 ≤ b.D.N
    omega
  have hnpos : 0 < b.n := by
    have h1 : b.O.N = b.n := b.node.1
    change 2 ≤ b.O.N at hN
    omega
  have hρ : 0 < D.ρ := b.ht.1
  have hr : 0 < b.r := by
    unfold Band.r
    exact radius_pos (by omega : 0 < D.N)
  have hA0 : 0 < b.A := by linarith
  have hH : 0 ≤ b.H := by
    change 0 ≤ b.r * b.A^(1/250:ℝ)
    positivity
  have hv : 0 < b.v := by
    have hpos : 0 < b.A^(-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
    exact lt_of_lt_of_le hpos b.floor
  have hu : 0 < b.u := by
    change 0 < b.r^(1/10:ℝ)
    exact Real.rpow_pos_of_pos hr _
  have hMargin := cutoff_margin_of_scales (f := f) (b := b) rfl
    (by linarith [hGeoA]) b.poly b.widthCtrl hScale hnpos
  have hTopMargin : (q:ℝ)+b.u+2*b.Δ ≤ f.top := by
    have hct : (q:ℝ)+b.A^(-(13/25:ℝ)) ≤ f.top := hClosed.2
    linarith
  have hΔ0 : 0 ≤ b.Δ := b.cdfCtrl.width_nonneg
  have htop1 : f.top < 1 := f.htop.2
  let cut : Level := shiftedCut b z
  have hcutVal : (cut:ℝ) = (q:ℝ)+b.u := by
    have hq0 : (0:ℝ) ≤ q := q.2.1
    show ((Set.projIcc (0:ℝ) 1 zero_le_one ((q:ℝ)+b.u) : Level) : ℝ) = _
    rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hqb : q < cut := by
    change (q:ℝ) < (cut:ℝ)
    rw [hcutVal]
    linarith
  have hSince : b.u ≤ (cut:ℝ)-(q:ℝ) := by
    rw [hcutVal]
    linarith
  have hcutTop : (cut:ℝ)+2*b.Δ ≤ f.top := by
    rw [hcutVal]
    exact hTopMargin
  have hCDF : b.v ≤ cdf D q := hClosed.1.1
  have hqp : q ≤ p := hOrder.le
  have hWidth' : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ b.H :=
    (le_abs_self _).trans hWidth
  have hAtomless : ∀ x : Level, freeMeasure D {x} = 0 := free_atom_zero D hClock hMass
  have hUle : (cut:ℝ)-(q:ℝ) ≤ b.u := by rw [hcutVal]; linarith
  have hCutMass := exterior_cutoff_mass D b.cdfCtrl hAtomless hqb.le hUle hcutTop
  have hThermal : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
  have hMpos : 0 ≤ b.M := by
    change 0 ≤ clockMass b.D.N b.D.β b.D.ρ
    unfold clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ.le)
  have hR : 0 ≤ b.R := by
    change 0 ≤ 4320*b.H/(b.M*b.v^2*b.u)
    exact div_nonneg (by positivity) (mul_nonneg (mul_nonneg hMpos (sq_nonneg _)) hu.le)
  have hT : 0 ≤ b.T q := by
    change 0 ≤ 8*physicalThermalSquare D q+2*b.R
    linarith
  have hTthermal : 8*physicalThermalSquare D q ≤ b.T q := by
    change 8*physicalThermalSquare D q ≤ 8*physicalThermalSquare D q+2*b.R
    linarith
  have hL : 0 ≤ 2*b.H := by positivity
  have hGm : Measurable (clippedExteriorWeight D b.H q) :=
    clippedExteriorWeight_measurable D b.H q
  have hGb : ∀ x, |clippedExteriorWeight D b.H q x| ≤ 2*b.H :=
    fun x => clippedExteriorWeight_bound D hH q x
  have hFrozenPrice := frozenExteriorPayoff_price D hN hρ hqp hqb hu hv
    hSince hCDF hWidth' hL hGb
  have hFrozen : |frozen b z| ≤ 2*b.H*b.T q := by
    change |frozenExteriorPayoff D q p cut (clippedExteriorWeight D b.H q)| ≤ _
    simpa [Band.T, Band.R] using hFrozenPrice
  have hObsMeas : TreeTestMeasurable (fun (_ : Unit) U => observed b e z U) := by
    simpa only [SKSharp.Twig.observed, cut] using sameChildPhysical_measurable D hρ q p cut
      e.old e.x e.y hGm hL hGb
  have hCoeffMeas := allCoeff_tree_meas b e p q
  let W (U : CompactTree (Label 1)) := allCoeff b e z U*(observed b e z U-frozen b z)
  have hWMeas : TreeTestMeasurable (fun (_ : Unit) U => W U) := by
    intro T
    exact (hCoeffMeas T).mul ((hObsMeas T).sub_const _)
  have hCold (U : CompactTree (Label 1)) : |observed b e z U-frozen b z| ≤ 3*b.H*b.T q := by
    by_cases hV : exteriorValid q e.old e.x e.y U
    · have hShape : shapeLabels (shapeOf U).1 = U.labels := by
        rw [← labels_realize (shapeOf U).1 (shapeOf U).2, realize_shapeOf]
      have hx := hV.2.2.1
      rw [← hShape] at hx
      have hy := hV.2.2.2
      rw [← hShape] at hy
      have hRaw := rawExteriorPayoff_thermal D hN hρ hqp (shapeOf U).1
        (CompactShape.clip q (shapeOf U).1 (shapeOf U).2)
        (clip_ordered q (shapeOf U).1 (shapeOf U).2) e.old e.x e.y hx hy hGm hL hGb
      have hObs : observed b e z U = rawExteriorPayoff D q p (shapeOf U).1
          (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) e.old e.x e.y
          (clippedExteriorWeight D b.H q) := by
        unfold SKSharp.Twig.observed sameChildPhysical
        split
        · rfl
        · contradiction
      rw [hObs]
      calc |rawExteriorPayoff D q p (shapeOf U).1
            (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) e.old e.x e.y
            (clippedExteriorWeight D b.H q)-frozen b z|
          ≤ |rawExteriorPayoff D q p (shapeOf U).1
              (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) e.old e.x e.y
              (clippedExteriorWeight D b.H q)|+|frozen b z| := abs_sub _ _
        _ ≤ 2*b.H*(4*physicalThermalSquare D q)+2*b.H*b.T q :=
          add_le_add (hRaw.trans_eq (by ring)) hFrozen
        _ ≤ b.H*b.T q+2*b.H*b.T q := by
          nlinarith [mul_le_mul_of_nonneg_left hTthermal hH]
        _ = 3*b.H*b.T q := by ring
    · have hObs : observed b e z U = frozen b z := by
        unfold SKSharp.Twig.observed sameChildPhysical
        split
        · contradiction
        · rfl
      rw [hObs, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hH) hT
  have hG0 : 0 ≤ 4*b.H*Real.sqrt b.R*Real.sqrt (b.T q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hGood (U : CompactTree (Label 1)) (hQuiet : U.windowForks (Ioc q cut) = 0) :
      |observed b e z U-frozen b z| ≤ 4*b.H*Real.sqrt b.R*Real.sqrt (b.T q) := by
    by_cases hV : exteriorValid q e.old e.x e.y U
    · have hShape : shapeLabels (shapeOf U).1 = U.labels := by
        rw [← labels_realize (shapeOf U).1 (shapeOf U).2, realize_shapeOf]
      have hold := hV.2.1
      rw [← hShape] at hold
      have hx := hV.2.2.1
      rw [← hShape] at hx
      have hy := hV.2.2.2
      rw [← hShape] at hy
      have hRaw := rawExteriorPayoff_replace D hN hρ hqp hqb hu hv hSince hCDF hWidth'
        (shapeOf U).1 (CompactShape.clip q (shapeOf U).1 (shapeOf U).2)
        (quiet_cutoff_ordered U hV.1 hQuiet) e.old e.x e.y
        hold hx hy hGm hL hGb
      have hObs : observed b e z U = rawExteriorPayoff D q p (shapeOf U).1
          (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) e.old e.x e.y
          (clippedExteriorWeight D b.H q) := by
        unfold SKSharp.Twig.observed sameChildPhysical
        split
        · rfl
        · contradiction
      rw [hObs]
      have hRaw' : |rawExteriorPayoff D q p (shapeOf U).1
          (CompactShape.clip q (shapeOf U).1 (shapeOf U).2) e.old e.x e.y
          (clippedExteriorWeight D b.H q) - frozen b z| ≤
          2*(2*b.H)*Real.sqrt b.R*Real.sqrt (b.T q) := hRaw
      linarith
    · have hObs : observed b e z U = frozen b z := by
        unfold SKSharp.Twig.observed sameChildPhysical
        split
        · contradiction
        · rfl
      rw [hObs, sub_self, abs_zero]
      exact hG0
  have hWCold (U : CompactTree (Label 1)) : |W U| ≤ 3*4608*b.H*b.T q := by
    calc |W U| = |allCoeff b e z U| * |observed b e z U-frozen b z| := abs_mul _ _
      _ ≤ 4608*(3*b.H*b.T q) := mul_le_mul (coefficient_bound b e z U) (hCold U)
          (abs_nonneg _) (by norm_num)
      _ = 3*4608*b.H*b.T q := by ring
  have hWGood (U : CompactTree (Label 1)) (hQuiet : U.windowForks (Ioc q cut) = 0) :
      |W U| ≤ 4*4608*b.H*Real.sqrt b.R*Real.sqrt (b.T q) := by
    calc |W U| = |allCoeff b e z U| * |observed b e z U-frozen b z| := abs_mul _ _
      _ ≤ 4608*(4*b.H*Real.sqrt b.R*Real.sqrt (b.T q)) :=
          mul_le_mul (coefficient_bound b e z U) (hGood U hQuiet) (abs_nonneg _) (by norm_num)
      _ = 4*4608*b.H*Real.sqrt b.R*Real.sqrt (b.T q) := by ring
  have hfinD : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let cw := CompactWeights.ofFree D.s (freeMeasure D)
  have hcw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  have hRunPrice := exterior_twig_run_price q e.old e.x e.y (freeMeasure D)
    hAtomless D.s D.floorRange.1.le (Sites.freeMass D).le (Ioc q cut) measurableSet_Ioc
    W hWMeas (B := 3*4608*b.H*b.T q) (G := 4*4608*b.H*Real.sqrt b.R*Real.sqrt (b.T q))
    (by nlinarith [mul_nonneg hH hT]) (by nlinarith [hG0]) hWCold hWGood
  let Ttree := CompactTree.twig e.old
  let A (U : CompactTree (Label 1)) := allCoeff b e z U*observed b e z U
  let B (U : CompactTree (Label 1)) := frozen b z*allCoeff b e z U
  have hAMeas : TreeTestMeasurable (fun (_ : Unit) U => A U) := by
    intro T
    exact (hCoeffMeas T).mul (hObsMeas T)
  have hBMeas : TreeTestMeasurable (fun (_ : Unit) U => B U) := by
    intro T
    exact (hCoeffMeas T).const_mul _
  have hAAbs (U : CompactTree (Label 1)) : ‖A U‖ ≤ 5*4608*b.H*b.T q := by
    have hobs : |observed b e z U| ≤ 5*b.H*b.T q := by
      calc |observed b e z U| = |(observed b e z U-frozen b z)+frozen b z| := by ring_nf
        _ ≤ |observed b e z U-frozen b z|+|frozen b z| := abs_add_le _ _
        _ ≤ 3*b.H*b.T q+2*b.H*b.T q := add_le_add (hCold U) hFrozen
        _ = 5*b.H*b.T q := by ring
    calc ‖A U‖ = |allCoeff b e z U| * |observed b e z U| := by
          rw [Real.norm_eq_abs]; exact abs_mul _ _
      _ ≤ 4608*(5*b.H*b.T q) := mul_le_mul (coefficient_bound b e z U) hobs
          (abs_nonneg _) (by norm_num)
      _ = 5*4608*b.H*b.T q := by ring
  have hBAbs (U : CompactTree (Label 1)) : ‖B U‖ ≤ 2*4608*b.H*b.T q := by
    calc ‖B U‖ = |frozen b z| * |allCoeff b e z U| := by
          rw [Real.norm_eq_abs]; exact abs_mul _ _
      _ ≤ (2*b.H*b.T q)*4608 := mul_le_mul hFrozen (coefficient_bound b e z U)
          (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hH) hT)
      _ = 2*4608*b.H*b.T q := by ring
  have hcwfin : IsFiniteMeasure cw.free := hfinD
  have hHT : 0 ≤ b.H*b.T q := mul_nonneg hH hT
  have hLinear := Ttree.run_static_sub cw hcw (by linarith)
    (CompactWeights.ofFree_left_measurable D.s (freeMeasure D))
    (CompactWeights.ofFree_right_measurable D.s (freeMeasure D)) q [e.x,e.y] A B
    hAMeas hBMeas (fun U => hAAbs U) (fun U => hBAbs U)
  have hRunConst : Ttree.run cw q [e.x,e.y] B =
      frozen b z*Ttree.run cw q [e.x,e.y] (allCoeff b e z) := by
    dsimp [B]
    rw [CompactTree.run_mulConst]
  have hClip := hCI e z hOrder
  have hIdent : Ttree.run cw q [e.x,e.y] W =
      ordE b e z-frozen b z*exterior D q e (allCoeff b e z) := by
    calc Ttree.run cw q [e.x,e.y] W =
          Ttree.run cw q [e.x,e.y] (fun U => A U-B U) := by
            congr 1
            funext U
            dsimp [W, A, B]
            ring
      _ = Ttree.run cw q [e.x,e.y] A-Ttree.run cw q [e.x,e.y] B := hLinear
      _ = ordE b e z-frozen b z*exterior D q e (allCoeff b e z) := by
            rw [hClip, hRunConst]
            rfl
  have hFinal := hRunPrice
  change |Ttree.run cw q [e.x,e.y] W| ≤ _ at hFinal
  rw [hIdent] at hFinal
  have hMassTerm : (freeMeasure D).real (Ioc q cut) ≤ f.C*(b.u+b.Δ) := hCutMass
  have hC1 := f.hC
  have hcoef1 : 276480000*f.C ≤ 300000000*f.C := by linarith
  have hcoef2 : 184320000 ≤ 300000000*f.C := by linarith
  have hX : 0 ≤ b.H*((b.u+b.Δ)*b.T q) :=
    mul_nonneg hH (mul_nonneg (by linarith) hT)
  have hY : 0 ≤ b.H*(Real.sqrt b.R*Real.sqrt (b.T q)) :=
    mul_nonneg hH (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hEstimate : |ordE b e z-frozen b z*exterior D q e (allCoeff b e z)| ≤
      (300000000*f.C)*b.H*((b.u+b.Δ)*b.T q+Real.sqrt b.R*Real.sqrt (b.T q)) := by
    calc |ordE b e z-frozen b z*exterior D q e (allCoeff b e z)|
        ≤ 20000*(3*4608*b.H*b.T q)*((freeMeasure D).real (Ioc q cut))+
          10000*(4*4608*b.H*Real.sqrt b.R*Real.sqrt (b.T q)) := hFinal
      _ ≤ 20000*(3*4608*b.H*b.T q)*(f.C*(b.u+b.Δ))+
          10000*(4*4608*b.H*Real.sqrt b.R*Real.sqrt (b.T q)) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hMassTerm (by linarith)) le_rfl
      _ = 276480000*f.C*(b.H*((b.u+b.Δ)*b.T q))+
          184320000*(b.H*(Real.sqrt b.R*Real.sqrt (b.T q))) := by ring
      _ ≤ (300000000*f.C)*(b.H*((b.u+b.Δ)*b.T q))+
          (300000000*f.C)*(b.H*(Real.sqrt b.R*Real.sqrt (b.T q))) :=
            add_le_add (mul_le_mul_of_nonneg_right hcoef1 hX)
              (mul_le_mul_of_nonneg_right hcoef2 hY)
      _ = (300000000*f.C)*b.H*((b.u+b.Δ)*b.T q+Real.sqrt b.R*Real.sqrt (b.T q)) := by ring
  exact ⟨hFrozen, hEstimate⟩

public theorem TwigReplacement : SKSharp.Twig.ReplacementStatement := by
  intro f
  refine ⟨300000000*f.C, by linarith [f.hC], ?_⟩
  unfold Often
  filter_upwards [margin_scales_eventually f] with n hScale
  intro b hbn hCI
  have hScaleB : MarginScale f b.n := by
    rw [hbn]
    exact hScale
  change Replacement b (300000000*f.C)
  unfold Replacement
  intro π hOrd e
  have hOrdGeometry : ActualOrderedGeometry b.D
      (earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U)
      (earlyLongKeep b.D b.h f.K.far f.C) b.H b.W (nativeNearHeight b.D) π := by
    change ActualOrderedGeometry _ _ _ _ _ _ _ at hOrd
    exact hOrd
  let χ := selected b π
  have hχπ : χ ≤ π := by
    dsimp [χ, selected]
    exact selectedPairList_le _ _ _ _ _ _
  have hPairAE := hOrdGeometry.pair.filter_mono (ae_mono hχπ)
  have hOrderAE : ∀ᵐ z ∂χ, z.2 < z.1 := hPairAE.mono fun z hz => hz.1
  have hWidthAE : ∀ᵐ z ∂χ,
      |expectedSelfOverlap b.D z.1-expectedSelfOverlap b.D z.2| ≤ b.H :=
    hPairAE.mono fun z hz => by
      rcases hz with ⟨_,_,_,_,_,hW,_,_,_,_⟩
      exact hW
  obtain ⟨_,_,_,_,_,_,hClosedBand,_⟩ := b.geometry
  let η₀ := earlyLongOriginal b.O b.D f.top b.h f.K.far b.U
  have hη0 : ∀ᵐ x ∂η₀, x ∈ closedBand b.D f.top b.A b.v :=
    hClosedBand.mono fun x hx => hx.1
  have hηRestrict : earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U ≤ η₀ := by
    unfold earlyLongBand
    exact Measure.restrict_le_self
  have hχEarlier : χ.map Prod.snd ≤ η₀ := by
    calc χ.map Prod.snd ≤ π.map Prod.snd := Measure.map_mono hχπ measurable_snd
      _ ≤ earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U := hOrdGeometry.earlier
      _ ≤ η₀ := hηRestrict
  have hClosedAE : ∀ᵐ z ∂χ, z.2 ∈ closedBand b.D f.top b.A b.v :=
    ae_of_ae_map measurable_snd.aemeasurable (hη0.filter_mono (ae_mono hχEarlier))
  filter_upwards [hOrderAE, hWidthAE, hClosedAE] with z hOrder hWidth hClosed
  exact replacement_point b e z hCI hScaleB hOrder hWidth hClosed

end SKSharp.Short.Proofs
