module
public import SX.Lower.Assembly.Identities
public import SX.Lower.Assembly.Current
public import SX.Lower.Statements.Secant
public import SX.Lower.Statements.Cubic

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section

theorem mean_of_square (h : Inputs) (sq : SquareStatement) (j : JensenStatement)
    (f : FreshRegularStatement) (q : QuickStatement) (id : IdentitiesStatement)
    (total : TotalSquareStatement) : MeanStatement := by
  intro P
  obtain ⟨C,hC⟩ := total P
  obtain ⟨G,hG⟩ := h.geo P
  obtain ⟨B,hB⟩ := q P
  refine ⟨C, Along.mono (Along.and hC (Along.and hG (Along.and hB
    (Along.and (h.charts P) (id P))))) ?_⟩
  rintro X ⟨u,g,v,c,y⟩
  have z := sq P X g.tiling
  have it : Integrable (X.total [] false) X.χ :=
    ((c.regular [] (Nat.zero_le _) 3 false).add (f P G X g c [] (Nat.zero_le _) false)).add
      (v [] (Nat.zero_le _) false).1
  have im : Integrable X.meanRemainder X.χ :=
    it.congr (X.inRegion.mono fun x hx => (y.1 x hx).symm)
  have iv : Bill X.square (Sample.delta X.meanRemainder) (2^C * X.r^3) := by
    apply u.replace
    filter_upwards [z.supported] with w hw
    unfold Sample.delta
    rw [y.1 _ hw.1, y.1 _ hw.2.1]
  obtain ⟨a,hi,ha⟩ := j P X g.tiling z _ _ im iv
  have e (i) : (fun x => clockError X.D x - a i - blend X.D * X.r * X.Z [] x) =
      fun x => X.meanRemainder x - a i := by
    funext x
    unfold Sample.meanRemainder
    ring
  refine ⟨a,fun i h' => ?_,?_⟩
  · rw [e]
    exact hi i h'
  simpa only [e] using ha

theorem Sample.Wpos {P} {G} {X : Sample P} (g : X.Geo G) : 0 ≤ X.W := by
  unfold W slopeCost
  exact Finset.sum_nonneg fun _ _ => cellAbs_nonneg g.tiling.length.le _

theorem Sample.cap_add {P} {G} {X : Sample P} (g : X.Geo G) (j A B : ℕ) :
    X.cap j A + X.cap j B ≤ X.cap j (1+(A+B)) := by
  unfold cap
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (twoRates _ _ _ (add_nonneg (sq_nonneg _) (Wpos g))) X.rpos.le

theorem Sample.cheap {P} {G} {X : Sample P} (g : X.Geo G) (j A : ℕ) :
    Sides.price j A * X.r^3 ≤ X.cap j A := by
  unfold cap
  rw [mul_add, mul_add]
  exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right
    (mul_nonneg X.rpos.le (mul_nonneg (Sides.price_pos _ _).le (Wpos g))))

theorem balance_of_delta (h : Inputs) (l : LeftStatement) (id : IdentitiesStatement)
    (d : TotalDeltaStatement) : BalanceStatement := by
  intro P
  obtain ⟨A,hA⟩ := l P
  obtain ⟨B,hB⟩ := d P
  obtain ⟨G,hG⟩ := h.geo P
  refine ⟨1+((1+(A+A))+B), Along.mono (Along.and hA (Along.and hB
    (Along.and hG (id P)))) ?_⟩
  rintro X ⟨a,b,g,y⟩ s hs
  have left := ((a s hs true).minus (a s hs false)).weaken (Sample.cap_add g s.length A A)
  have right := (b s hs).weaken (Sample.cheap g _ _)
  apply ((left.minus right).weaken (Sample.cap_add g _ _ _)).replace
  filter_upwards [X.inRegion] with x hx
  simp only [History.increment, Pi.sub_apply, y.2 s hs true x hx, y.2 s hs false x hx]
  ring

theorem split_of_prices (h : Inputs) (c : SecantCellsStatement)
    (a : BalanceStatement) (b : MovingStatement) : SplitStatement := by
  intro P
  obtain ⟨A,hA⟩ := a P
  obtain ⟨B,hB⟩ := b P
  obtain ⟨G,hG⟩ := h.geo P
  refine ⟨1+(A+B), Along.mono (Along.and hA (Along.and hB hG)) ?_⟩
  rintro X ⟨m,v,g⟩ s hs
  exact ⟨_,_,((c P G X g).1 _ _).mp (m s hs),v s hs,
    (add_le_add le_rfl (Sample.cheap g s.length B)).trans (Sample.cap_add g _ A B)⟩

theorem rate_mono (j : ℕ) {A B : ℕ} (h : A ≤ B) : Sides.price j A ≤ Sides.price j B :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

theorem rows_of_parts (h : Inputs) (m : MeanStatement) (c : SplitStatement)
    (t : TerminalStatement) : RowsStatement := by
  intro P
  obtain ⟨A,hA⟩ := m P
  obtain ⟨B,hB⟩ := c P
  obtain ⟨D,hD⟩ := t P
  obtain ⟨G,hG⟩ := h.geo P
  let C := A+B+D
  refine ⟨C, Along.mono (Along.and hA (Along.and hB (Along.and hD hG))) ?_⟩
  rintro X ⟨⟨a,hi,ha⟩,hc,ht,g⟩
  refine ⟨a,fun s hs => (ht s hs).regular,hi,ha.trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by unfold C; omega))
      (pow_nonneg X.rpos.le _)
  · intro j hj s hs
    subst j
    obtain ⟨U,V,p,q,w⟩ := hc s hj
    exact ⟨X.slot (row s) 1,U,V,p,q,w.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rate_mono _ (show B ≤ C by unfold C; omega))
        (add_nonneg (sq_nonneg _) (Sample.Wpos g))) X.rpos.le)⟩
  · intro s hs
    have u := ht s hs.le
    exact ⟨u.regular,u.bound.trans ((rate_mono s.length (show D ≤ C by unfold C; omega)).trans_eq
      (by rw [hs]; rfl))⟩

theorem lowerSplit_of_rows (ad : AdmissionStatement) (r : RowsStatement) :
    LowerSplitRowsStatement := by
  intro β hβ J A hA
  let P : Parameters := ⟨β,hβ,J,A,hA⟩
  obtain ⟨C,hC⟩ := r P
  have hw := J.width
  refine ⟨P.η,C,div_pos (sub_pos.mpr hw) (by norm_num),?_,?_⟩
  · change 4096*((J.c-J.a)/8192) < J.c-J.a
    linarith
  filter_upwards [ad P,hC] with b hb ub
  filter_upwards [hb,ub] with n hn un
  intro rad L R m t D hN hB hρ hs v hf hd d ht hl hfit
  obtain ⟨b₁,n₂,w⟩ := hn
  obtain ⟨ρ,clock,mass⟩ := w D hN hB hρ hs v hf hd
  let X : Sample P := ⟨b,n,b₁,n₂,D,hN,hB,hρ,hs,v,hf,hd,d,ht,hl,hfit,ρ,clock,mass⟩
  obtain ⟨a,g⟩ := un X rfl rfl
  exact ⟨a,X.Z,g⟩

end
end SKSharp.Low
