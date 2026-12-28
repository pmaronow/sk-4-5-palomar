module
public import SX.Short.Statements.MovingPrices

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical Topology ENNReal
open SKSharp.UpperFlank SKSharp.BudgetScale

private theorem moving_price_mono_depth {a b k : ℕ} (hab : a ≤ b) :
    SKSharp.Sides.price a k ≤ SKSharp.Sides.price b k := by
  unfold SKSharp.Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.succ_le_succ hab) 2)

private theorem moving_smooth_price_absorb (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      SKSharp.Sides.price (shortResponseDepth n + 2) a *
        (1 + SKSharp.Sides.price (shortResponseDepth n) b) *
          ((shortResponseDepth n : ℝ) + 4) ≤
        (SKSharp.radius n) ^ (-(19/200:ℝ)) := by
  let t : ℕ → ℝ := fun n => (BudgetScale.ell n) ^ (1/3:ℝ)
  let K : ℝ := (a:ℝ) + b
  have htend : Tendsto t atTop atTop := by
    dsimp [t]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      BudgetScale.ell_tendsto
  let M : ℝ := 10000*(K+1)
  have hM : 0 < M := by dsimp [M,K]; positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), htend.eventually_ge_atTop M] with n hn ht
  have hℓ1 : 1 ≤ BudgetScale.ell n := BudgetScale.ell_ge_one hn
  have hℓpos : 0 < BudgetScale.ell n := by linarith
  have htpos : 0 < t n := Real.rpow_pos_of_pos hℓpos _
  have ht1 : 1 ≤ t n := by
    dsimp [t]
    exact Real.one_le_rpow hℓ1 (by norm_num)
  have hℓcube : BudgetScale.ell n = (t n)^3 := by
    dsimp [t]
    have hpow : ((BudgetScale.ell n) ^ (1/3:ℝ)) ^ 3 = BudgetScale.ell n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓpos.le]
      norm_num
    exact hpow.symm
  have hdsize := shortResponseDepth_size hn
  have hd1 : (shortResponseDepth n:ℝ)+1 ≤ 5*t n := by
    simpa [t] using hdsize
  have hd3 : (shortResponseDepth n:ℝ)+3 ≤ 7*t n := by
    have hcast : (shortResponseDepth n:ℝ)+3 =
        ((shortResponseDepth n:ℝ)+1)+2 := by ring
    rw [hcast]
    nlinarith only [hd1, ht1]
  have hd5 : (shortResponseDepth n:ℝ)+5 ≤ 9*t n := by
    have hcast : (shortResponseDepth n:ℝ)+5 =
        ((shortResponseDepth n:ℝ)+1)+4 := by ring
    rw [hcast]
    nlinarith only [hd1, ht1]
  have hKnonneg : 0 ≤ K := by dsimp [K]; positivity
  have htLarge : 10000*(K+1) ≤ t n := by simpa [M] using ht
  have hExpBound :
      K*((shortResponseDepth n:ℝ)+3)^2 + (shortResponseDepth n:ℝ)+5 ≤
        (1/100:ℝ)*(t n)^3 := by
    have hKsq : K*((shortResponseDepth n:ℝ)+3)^2 ≤
        49*K*(t n)^2 := by
      have hs : ((shortResponseDepth n:ℝ)+3)^2 ≤ (7*t n)^2 := by
        nlinarith [hd3]
      nlinarith [mul_le_mul_of_nonneg_left hs hKnonneg]
    have hKlin : 49*K*(t n)^2 ≤ (49/10000:ℝ)*(t n)^3 := by
      have := mul_le_mul_of_nonneg_right
        (show 49*K ≤ (49/10000:ℝ)*t n by
          dsimp [K] at htLarge ⊢
          nlinarith)
        (sq_nonneg (t n))
      nlinarith [this]
    have hlin : (shortResponseDepth n:ℝ)+5 ≤
        (9/10000:ℝ)*(t n)^3 := by
      have h := mul_le_mul_of_nonneg_left (show 9 ≤ (9/10000:ℝ)*(t n)^2 by
        have hsq : (10000:ℝ)^2 ≤ (t n)^2 := by nlinarith [htLarge]
        nlinarith) (by positivity : 0 ≤ t n)
      have h' : 9*t n ≤ (9/10000:ℝ)*(t n)^3 := by
        nlinarith [h]
      exact le_trans hd5 h'
    nlinarith [hKsq, hKlin, hlin]
  have hE :
      (a:ℝ)*((shortResponseDepth n:ℝ)+3)^2 +
        (b:ℝ)*((shortResponseDepth n:ℝ)+1)^2 +
          (shortResponseDepth n:ℝ)+5 ≤ (1/100:ℝ)*(t n)^3 := by
    have hsquare : ((shortResponseDepth n:ℝ)+1)^2 ≤
        ((shortResponseDepth n:ℝ)+3)^2 := by nlinarith
    have hsum : (a:ℝ)*((shortResponseDepth n:ℝ)+3)^2 +
        (b:ℝ)*((shortResponseDepth n:ℝ)+1)^2 ≤
          K*((shortResponseDepth n:ℝ)+3)^2 := by
      dsimp [K]
      nlinarith [mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg b)]
    calc
      _ ≤ K*((shortResponseDepth n:ℝ)+3)^2 + (shortResponseDepth n:ℝ)+5 := by
        nlinarith [hsum]
      _ ≤ (1/100:ℝ)*(t n)^3 := hExpBound
  have hExpGoal :
      (1/100:ℝ)*(t n)^3 ≤ (19/200:ℝ)*(BudgetScale.ell n-1) := by
    rw [hℓcube]
    nlinarith [show (0:ℝ) ≤ (t n)^3 by positivity]
  have hLog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  let E : ℝ := (a:ℝ)*((shortResponseDepth n:ℝ)+3)^2 +
        (b:ℝ)*((shortResponseDepth n:ℝ)+1)^2 +
          (shortResponseDepth n:ℝ)+5
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hpow :
      (2:ℝ) ^ E ≤
        Real.exp ((19/200:ℝ)*(BudgetScale.ell n-1)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    calc
      Real.log 2 * E ≤ E := by
        simpa using mul_le_mul_of_nonneg_right hLog2 hE0
      _ ≤ (1/100:ℝ)*(t n)^3 := hE
      _ ≤ (19/200:ℝ)*(BudgetScale.ell n-1) := hExpGoal
  have hradius : (SKSharp.radius n) ^ (-(19/200:ℝ)) =
      Real.exp ((19/200:ℝ)*(BudgetScale.ell n-1)) := by
    rw [Real.rpow_def_of_pos (SKSharp.radius_pos hn)]
    have hlog : Real.log (SKSharp.radius n) = 1-BudgetScale.ell n := by
      dsimp [BudgetScale.ell]
      ring
    rw [hlog]
    congr 1
    ring
  have hprice1 : SKSharp.Sides.price (shortResponseDepth n+2) a =
      (2:ℝ)^((a:ℝ)*((shortResponseDepth n:ℝ)+3)^2) := by
    unfold SKSharp.Sides.price
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hprice2 : (SKSharp.Sides.price (shortResponseDepth n) b) =
      (2:ℝ)^((b:ℝ)*((shortResponseDepth n:ℝ)+1)^2) := by
    unfold SKSharp.Sides.price
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hpriceLower : 1 ≤ SKSharp.Sides.price (shortResponseDepth n) b := by
    unfold SKSharp.Sides.price
    exact one_le_pow₀ (by norm_num)
  have hP1pos : 0 < SKSharp.Sides.price (shortResponseDepth n+2) a :=
    SKSharp.Sides.price_pos _ _
  have hsumPrice :
      SKSharp.Sides.price (shortResponseDepth n+2) a *
        (1+SKSharp.Sides.price (shortResponseDepth n) b) *
          ((shortResponseDepth n:ℝ)+4) ≤ (2:ℝ)^E := by
    have htwice : 1+SKSharp.Sides.price (shortResponseDepth n) b ≤
        2*SKSharp.Sides.price (shortResponseDepth n) b := by linarith
    have hcount : ((shortResponseDepth n:ℝ)+4) ≤
        (2:ℝ)^((shortResponseDepth n:ℝ)+4) := by
      have hh := BudgetScale.nat_le_two_pow (shortResponseDepth n+4)
      calc ((shortResponseDepth n:ℝ)+4) = ((shortResponseDepth n+4 : ℕ):ℝ) := by push_cast; ring
        _ ≤ (2:ℝ)^(shortResponseDepth n+4) := hh
        _ = (2:ℝ)^((shortResponseDepth n:ℝ)+4) := by
          rw [← Real.rpow_natCast]; push_cast; ring_nf
    have hc4 : (0:ℝ) ≤ (shortResponseDepth n:ℝ)+4 := by positivity
    have hmm := mul_le_mul htwice hcount hc4 (by positivity)
    have h1 : SKSharp.Sides.price (shortResponseDepth n+2) a *
        (1+SKSharp.Sides.price (shortResponseDepth n) b) *
          ((shortResponseDepth n:ℝ)+4) ≤
        (SKSharp.Sides.price (shortResponseDepth n+2) a * 2) *
          (SKSharp.Sides.price (shortResponseDepth n) b *
            (2:ℝ)^((shortResponseDepth n:ℝ)+4)) := by
      calc _ = SKSharp.Sides.price (shortResponseDepth n+2) a *
            ((1+SKSharp.Sides.price (shortResponseDepth n) b) *
              ((shortResponseDepth n:ℝ)+4)) := by ring
        _ ≤ SKSharp.Sides.price (shortResponseDepth n+2) a *
            ((2*SKSharp.Sides.price (shortResponseDepth n) b) *
              (2:ℝ)^((shortResponseDepth n:ℝ)+4)) :=
            mul_le_mul_of_nonneg_left hmm hP1pos.le
        _ = _ := by ring
    have h2pos : (0:ℝ) < 2 := by norm_num
    have h2 : (SKSharp.Sides.price (shortResponseDepth n+2) a * 2) *
          (SKSharp.Sides.price (shortResponseDepth n) b *
            (2:ℝ)^((shortResponseDepth n:ℝ)+4)) = (2:ℝ)^E := by
      calc _ = ((2:ℝ)^((a:ℝ)*((shortResponseDepth n:ℝ)+3)^2) * (2:ℝ)^(1:ℝ)) *
            ((2:ℝ)^((b:ℝ)*((shortResponseDepth n:ℝ)+1)^2) *
              (2:ℝ)^((shortResponseDepth n:ℝ)+4)) := by
            rw [hprice1, hprice2, Real.rpow_one]
        _ = (2:ℝ)^(((a:ℝ)*((shortResponseDepth n:ℝ)+3)^2 + 1) +
            ((b:ℝ)*((shortResponseDepth n:ℝ)+1)^2 + ((shortResponseDepth n:ℝ)+4))) := by
            rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
        _ = (2:ℝ)^E := by congr 1; simp only [E]; ring
    exact h1.trans h2.le
  calc
    _ ≤ (2:ℝ)^E := hsumPrice
    _ ≤ Real.exp ((19/200:ℝ)*(BudgetScale.ell n-1)) := hpow
    _ = (SKSharp.radius n)^(-(19/200:ℝ)) := hradius.symm

private theorem moving_thermal_coord_majorant
    {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    (D : Trial) (r : ℝ) (hpin : Integrable
      (fun q => Real.sqrt (physicalThermalSquare D q)) (freeMeasure D))
    (hpinC : (∫ q, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) ≤ r^(7/5:ℝ)/8)
    {p : Z → Level} (hp : Measurable p)
    (hmap : χ.map p ≤ freeMeasure D) :
    SKSharp.Moving.Majorant χ (fun z => Real.sqrt (physicalThermalSquare D (p z)))
      (r^(7/5:ℝ)/8) := by
  let g : Level → ℝ := fun q => Real.sqrt (physicalThermalSquare D q)
  have hmapInt : Integrable g (χ.map p) := hpin.mono_measure hmap
  have hcomp : Integrable (fun z => g (p z)) χ :=
    (integrable_map_measure hmapInt.aestronglyMeasurable hp.aemeasurable).1 hmapInt
  have hEq : (∫ z, g (p z) ∂χ) = ∫ q, g q ∂(χ.map p) := by
    symm
    exact integral_map hp.aemeasurable hmapInt.aestronglyMeasurable
  refine ⟨fun z => g (p z), hcomp, ?_, Filter.Eventually.of_forall fun z => ?_⟩
  · rw [hEq]
    exact (integral_mono_measure hmap
      (Filter.Eventually.of_forall fun q => Real.sqrt_nonneg _)
      hpin).trans hpinC
  · exact ⟨Real.sqrt_nonneg _, le_rfl⟩

private theorem moving_majorant_sum_finset
    {Z ι : Type} [MeasurableSpace Z] {χ : Measure Z}
    (s : Finset ι) (F : ι → Z → ℝ) (C : ι → ℝ)
    (hF : ∀ i ∈ s, SKSharp.Moving.Majorant χ (F i) (C i)) :
    SKSharp.Moving.Majorant χ (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hz : SKSharp.Moving.Majorant χ (fun _ : Z => (0:ℝ)) 0 := by
        refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, Filter.Eventually.of_forall fun _ => ?_⟩
        · simp
        · simp
      simpa using hz
  | @insert a s ha ih =>
      have hsum := SKSharp.Moving.Majorant.add
        (hF a (Finset.mem_insert_self a s))
        (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
      rw [Finset.sum_insert ha]
      simp_rw [Finset.sum_insert ha]
      exact hsum

private theorem moving_constant_majorant
    {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ] {c : ℝ}
    (hc : 0 ≤ c) (hχ : χ.real univ ≤ 2) :
    SKSharp.Moving.Majorant χ (fun _ : Z => c) (2*c) := by
  refine ⟨fun _ => c, integrable_const c, ?_, Filter.Eventually.of_forall fun _ => ?_⟩
  · calc
      (∫ z, c ∂χ) = χ.real univ * c := by rw [integral_const, smul_eq_mul]
      _ ≤ 2*c := mul_le_mul_of_nonneg_right hχ hc
  · exact ⟨hc, le_rfl⟩

private theorem moving_arm_majorant
    {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (w : History.Word)
    (hu : u.Valid) (hmarks : u.Marks w) (hχ : u.χ.real univ ≤ 2)
    (hpin : Integrable (fun q => Real.sqrt (physicalThermalSquare x.D q))
      (freeMeasure x.D))
    (hpinC : (∫ q, Real.sqrt (physicalThermalSquare x.D q) ∂freeMeasure x.D) ≤
      x.r^(7/5:ℝ)/8) :
    SKSharp.Moving.Majorant u.χ
      (fun z => x.r^(7/5:ℝ) +
        ∑ i : Fin (u.len w), Real.sqrt (physicalThermalSquare x.D (u.past w z i)))
      (((u.len w:ℝ)+2)*x.r^(7/5:ℝ)) := by
  classical
  let h := u.len w
  have hχfinite : IsFiniteMeasure u.χ := hu.listFinite
  have hζfinite : IsFiniteMeasure u.ζ := hu.finite
  obtain ⟨hactive, -, hpastM, -, -⟩ := hmarks
  obtain ⟨cap, hcap⟩ := hu.caps
  have hζfree : u.ζ ≤ freeMeasure x.D := by
    exact hcap.sub.trans (x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self)
  have hmarg : ∀ i : Fin h, u.χ.map (fun z => u.past w z i) ≤ freeMeasure x.D := by
    intro i
    exact (rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom
      hu.growth.markDom (hactive i)).trans hζfree
  have hcoord : ∀ i : Fin h,
      SKSharp.Moving.Majorant u.χ
        (fun z => Real.sqrt (physicalThermalSquare x.D (u.past w z i)))
        (x.r^(7/5:ℝ)/8) := by
    intro i
    exact moving_thermal_coord_majorant x.D x.r hpin hpinC (hpastM i) (hmarg i)
  have hsum := moving_majorant_sum_finset (Finset.univ : Finset (Fin h))
    (fun i z => Real.sqrt (physicalThermalSquare x.D (u.past w z i)))
    (fun _ => x.r^(7/5:ℝ)/8) (fun i _ => hcoord i)
  have hrpow : 0 ≤ x.r^(7/5:ℝ) := Real.rpow_nonneg (radius_pos x.D.positiveSize).le _
  have hconst := moving_constant_majorant u.χ hrpow hχ
  have hadd := SKSharp.Moving.Majorant.add hconst hsum
  have hsumC : (∑ i ∈ (Finset.univ : Finset (Fin h)), x.r^(7/5:ℝ)/8) =
      (h:ℝ)*x.r^(7/5:ℝ)/8 := by simp [h, Finset.sum_const, Fintype.card_fin]; ring
  have hbudget : 2*x.r^(7/5:ℝ) +
      (∑ i ∈ (Finset.univ : Finset (Fin h)), x.r^(7/5:ℝ)/8) ≤
        ((h:ℝ)+2)*x.r^(7/5:ℝ) := by
    rw [hsumC]
    nlinarith [mul_nonneg (Nat.cast_nonneg h) hrpow]
  exact hadd.enlarge hbudget

private theorem moving_smooth_at_core
    {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (j k : ℕ) (hw : w.length ≤ x.d) (hu : u.Valid)
    (hmarks : u.Marks w) (hgeo : SKSharp.Motion.Geometry u w j)
    (hraw : SKSharp.Motion.Raw u f w j)
    (hsm : ∀ h (d : SKSharp.MovingProbe f h), d.smoothAt k)
    (hpin : Integrable (fun q => Real.sqrt (physicalThermalSquare x.D q))
      (freeMeasure x.D))
    (hpinC : (∫ q, Real.sqrt (physicalThermalSquare x.D q) ∂freeMeasure x.D) ≤
      x.r^(7/5:ℝ)/8)
    (habs : SKSharp.Sides.price (x.d+2) k *
      (1+SKSharp.Sides.price x.d j) * ((x.d:ℝ)+4) ≤ x.r^(-(19/200:ℝ))) :
    ∀ θ, SKSharp.Moving.Majorant u.χ
      (fun z => |SKSharp.Motion.diff u f w z θ-SKSharp.Motion.jump u f w θ z|)
      (x.r^(23/10:ℝ)) := by
  classical
  have hχfinite : IsFiniteMeasure u.χ := hu.listFinite
  have hmarksKeep := hmarks
  obtain ⟨_, _, hpastM, _, hmarksAE⟩ := hmarks
  have hpriceRaw : ∀ᵐ z ∂u.χ, SKSharp.Motion.rms u f w z ≤ SKSharp.Sides.price w.length j :=
    hraw.price
  have hign : ∀ᵐ z ∂u.χ, shortTieIgnores x.D (u.raw f w z) := hraw.ignores
  have hr0 : 0 < x.r := radius_pos x.D.positiveSize
  have hrPow0 : 0 ≤ x.r^(199/200:ℝ) := Real.rpow_nonneg hr0.le _
  have hspan := hgeo.rsmall
  have hP0 : 0 ≤ SKSharp.Sides.price (u.len w) k :=
    (SKSharp.Sides.price_pos _ _).le
  have hPj0 : 0 ≤ SKSharp.Sides.price w.length j :=
    (SKSharp.Sides.price_pos _ _).le
  have hcoef0 : 0 ≤ SKSharp.Sides.price (u.len w) k *
      (1+SKSharp.Sides.price w.length j) :=
    mul_nonneg hP0 (by linarith)
  have hseed : u.seed ≤ 2 := by unfold ShortRun.seed; split <;> omega
  have hlen : u.len w ≤ x.d+2 := by
    unfold ShortRun.len
    omega
  have hpriceMono : SKSharp.Sides.price (u.len w) k ≤ SKSharp.Sides.price (x.d+2) k :=
    moving_price_mono_depth hlen
  have hmass : u.χ.real univ ≤ 2 := hgeo.mass
  have harmMaj := moving_arm_majorant u w hu hmarksKeep hmass hpin hpinC
  have hfactor0 : 0 ≤ (SKSharp.Sides.price (u.len w) k *
      (1+SKSharp.Sides.price w.length j))*x.r^(199/200:ℝ) :=
    mul_nonneg hcoef0 hrPow0
  have hscaled := harmMaj.scale hfactor0
  have hpw : SKSharp.Sides.price w.length j ≤ SKSharp.Sides.price x.d j :=
    moving_price_mono_depth hw
  have hfactorMono : 1+SKSharp.Sides.price w.length j ≤
      1+SKSharp.Sides.price x.d j := by
    simpa [add_comm] using add_le_add_right hpw 1
  have hAB : SKSharp.Sides.price (u.len w) k *
      (1+SKSharp.Sides.price w.length j) ≤
        SKSharp.Sides.price (x.d+2) k * (1+SKSharp.Sides.price x.d j) :=
    mul_le_mul hpriceMono hfactorMono (by linarith [hPj0])
      (SKSharp.Sides.price_pos _ _).le
  have hdcast : (u.len w:ℝ)+2 ≤ (x.d:ℝ)+4 := by
    exact_mod_cast (show u.len w + 2 ≤ x.d + 4 by omega)
  have hcoef : (SKSharp.Sides.price (u.len w) k *
      (1+SKSharp.Sides.price w.length j))*((u.len w:ℝ)+2) ≤
        SKSharp.Sides.price (x.d+2) k * (1+SKSharp.Sides.price x.d j) * ((x.d:ℝ)+4) :=
    mul_le_mul hAB hdcast (by positivity)
      (mul_nonneg (SKSharp.Sides.price_pos _ _).le
        (by linarith [SKSharp.Sides.price_pos x.d j]))
  have hcoefAbs : (SKSharp.Sides.price (u.len w) k *
      (1+SKSharp.Sides.price w.length j))*((u.len w:ℝ)+2) ≤
        x.r^(-(19/200:ℝ)) := hcoef.trans habs
  have hbudget :
      (SKSharp.Sides.price (u.len w) k * (1+SKSharp.Sides.price w.length j)) *
        x.r^(199/200:ℝ) * ((u.len w:ℝ)+2) * x.r^(7/5:ℝ) ≤ x.r^(23/10:ℝ) := by
    have hpow : x.r^(199/200:ℝ)*x.r^(7/5:ℝ) = x.r^(479/200:ℝ) := by
      rw [← Real.rpow_add hr0]
      norm_num
    have hpow2 : x.r^(-(19/200:ℝ))*x.r^(479/200:ℝ) = x.r^(23/10:ℝ) := by
      rw [← Real.rpow_add hr0]
      norm_num
    calc
      _ = ((SKSharp.Sides.price (u.len w) k *
          (1+SKSharp.Sides.price w.length j))*((u.len w:ℝ)+2)) *
            (x.r^(199/200:ℝ)*x.r^(7/5:ℝ)) := by ring
      _ ≤ x.r^(-(19/200:ℝ))*x.r^(479/200:ℝ) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hcoefAbs (Real.rpow_nonneg hr0.le _)
      _ = x.r^(23/10:ℝ) := hpow2
  refine fun θ => ?_
  have hpoint :
      (fun z => |SKSharp.Motion.diff u f w z θ-SKSharp.Motion.jump u f w θ z|) ≤ᵐ[u.χ]
        (fun z => (SKSharp.Sides.price (u.len w) k *
          (1+SKSharp.Sides.price w.length j))*x.r^(199/200:ℝ) *
            (x.r^(7/5:ℝ)+∑ i : Fin (u.len w),
              Real.sqrt (physicalThermalSquare x.D (u.past w z i)))) := by
    filter_upwards [hmarksAE, hign, hpriceRaw, hgeo.interval] with z hz hi hp hg
    obtain ⟨hdom, hlast, _⟩ := hz
    obtain ⟨ilast, hilast⟩ := hlast
    let d : SKSharp.MovingProbe f (u.len w) :=
      { v := u.past w z, t := u.base w z, chart := hdom,
        last := ⟨ilast, hilast.symm⟩, G := u.raw f w z, ignores := hi }
    let c := SKSharp.Motion.cut u w θ z
    have hint := hg θ
    have hc : u.base w z ≤ c := by simpa [c] using hint.1
    have hc1 : c < 1 := by simpa [c] using hint.2.1
    have hvs : (varianceMap x.D c:ℝ)-varianceMap x.D (u.base w z) ≤
        SKSharp.Motion.span u w := by simpa [c] using hint.2.2.1
    have hmono : varianceMap x.D (u.base w z) ≤ varianceMap x.D c := by
      have hv := (x.geometry.2.1).2.2.2.2.1.monotone
      exact hv hc
    have hspanD0 : 0 ≤ d.span c := by
      unfold SKSharp.MovingProbe.span d
      exact sub_nonneg.mpr (show varianceMap x.D (u.base w z) ≤ varianceMap x.D c from hmono)
    have hspanD : d.span c ≤ x.r^(199/200:ℝ) :=
      le_trans (by simpa [SKSharp.MovingProbe.span, d, c] using hvs) hspan
    have hsizeEq : d.size = SKSharp.Motion.rms u f w z := by
      unfold SKSharp.Motion.rms
      simp only [hdom, ↓reduceIte]
      rfl
    have hsize : d.size ≤ SKSharp.Sides.price w.length j := by
      rw [hsizeEq]
      exact hp
    have hpriceD : d.price k ≤ SKSharp.Sides.price (u.len w) k *
        (1+SKSharp.Sides.price w.length j) := by
      rw [SKSharp.MovingProbe.price]
      exact mul_le_mul_of_nonneg_left (by linarith) hP0
    have harm0 : 0 ≤ d.arm := by
      unfold SKSharp.MovingProbe.arm
      positivity
    have hsmooth := hsm (u.len w) d c ⟨hc, hc1⟩
    have hdiff : SKSharp.Motion.diff u f w z θ-SKSharp.Motion.jump u f w θ z =
        d.slope c-d.slope d.t-d.jump c := by rfl
    rw [hdiff]
    calc
      |d.slope c-d.slope d.t-d.jump c| ≤ d.price k*d.span c*d.arm := hsmooth
      _ ≤ (SKSharp.Sides.price (u.len w) k *
          (1+SKSharp.Sides.price w.length j))*x.r^(199/200:ℝ)*d.arm := by
        have hleft : d.price k*d.span c ≤
            (SKSharp.Sides.price (u.len w) k *
              (1+SKSharp.Sides.price w.length j))*x.r^(199/200:ℝ) :=
          mul_le_mul hpriceD hspanD hspanD0 hcoef0
        exact mul_le_mul_of_nonneg_right hleft harm0
      _ = (SKSharp.Sides.price (u.len w) k *
          (1+SKSharp.Sides.price w.length j))*x.r^(199/200:ℝ) *
            (x.r^(7/5:ℝ)+∑ i : Fin (u.len w),
              Real.sqrt (physicalThermalSquare x.D (u.past w z i))) := by rfl
  have hfinal := hscaled.mono hpoint
  have hbudget' : (SKSharp.Sides.price (u.len w) k *
      (1+SKSharp.Sides.price w.length j))*x.r^(199/200:ℝ) *
        ((u.len w:ℝ)+2)*x.r^(7/5:ℝ) ≤ x.r^(23/10:ℝ) := by
    simpa [mul_assoc] using hbudget
  exact hfinal.enlarge (by simpa [mul_assoc] using hbudget')

public theorem MovingSmoothIntegrated : SKSharp.MovingSmoothIntegratedStatement := by
  intro hpin hsm Z _ s j
  filter_upwards [hsm s] with k hk
  filter_upwards [hk, hpin s, moving_smooth_price_absorb k j] with n hkn hpn habs
  intro x hknA u hu f w hw hcore
  have hmarks : u.Marks w ∧ u.Stage w := hcore.1
  have hgeo : SKSharp.Motion.Geometry u w j := hcore.2.1
  have hraw : SKSharp.Motion.Raw u f w j := hcore.2.2
  have hN : x.D.N = n := by simpa only [ShortCase.D, atProfile] using x.time.1
  have hpinc := hpn x
  have habsX : SKSharp.Sides.price (x.d+2) k *
      (1+SKSharp.Sides.price x.d j) * ((x.d:ℝ)+4) ≤ x.r^(-(19/200:ℝ)) := by
    simpa [ShortCase.d, ShortCase.r, hN] using habs
  have hsmX : ∀ h (d : SKSharp.MovingProbe f h), d.smoothAt k :=
    fun h d => hkn x f h d
  exact moving_smooth_at_core u f w j k hw hu hmarks.1 hgeo hraw hsmX hpinc.1
    hpinc.2 habsX

end SKSharp.Short.Proofs
