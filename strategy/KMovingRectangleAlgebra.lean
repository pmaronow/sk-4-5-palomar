module
public import MovingRectangle

@[expose] public section

open Set MeasureTheory SKUpper
open scoped Classical BigOperators

namespace SKSharp.Moving
noncomputable section

variable {L R : StieltjesFunction Level} {B C : ℝ} {F G : Level → Level → ℝ}

theorem Rectangle.of_bounds (hB : 0≤B) (h₀ : ∀ x y,|F x y|≤B)
    (h₁ : ∀ x z, x≤z → ∀ y, |F z y-F x y|≤B*(L z-L x))
    (h₂ : ∀ y w, y≤w → ∀ x, |F x w-F x y|≤B*(R w-R y))
    (h₃ : ∀ x z, x≤z → ∀ y w, y≤w →
      |F z w-F z y-(F x w-F x y)|≤B*(L z-L x)*(R w-R y)) :
    Rectangle L R B F where
  slice y := ⟨hB,fun x => h₀ x y,fun x z hxz => h₁ x z hxz y⟩
  increment y w hyw := ⟨mul_nonneg hB (sub_nonneg.mpr (R.mono hyw)),h₂ y w hyw,
    fun x z hxz => (h₃ x z hxz y w hyw).trans_eq (by ring)⟩

theorem Rectangle.size (h : Rectangle L R B F) (x y : Level) : |F x y|≤B := (h.slice y).size x

theorem Rectangle.pos (h : Rectangle L R B F) : 0≤B := (h.slice 0).pos

theorem Rectangle.xinc (h : Rectangle L R B F) (x z : Level) (hxz : x≤z) (y : Level) :
    |F z y-F x y|≤B*(L z-L x) := (h.slice y).inc x z hxz

theorem Rectangle.yinc (h : Rectangle L R B F) (y w : Level) (hyw : y≤w) (x : Level) :
    |F x w-F x y|≤B*(R w-R y) := (h.increment y w hyw).size x

theorem Rectangle.mixed (h : Rectangle L R B F) (x z : Level) (hxz : x≤z) (y w : Level) (hyw : y≤w) :
    |F z w-F z y-(F x w-F x y)|≤B*(L z-L x)*(R w-R y) :=
  ((h.increment y w hyw).inc x z hxz).trans_eq (by ring)

theorem Rectangle.mono_bound (h : Rectangle L R B F) (hBC : B≤C) : Rectangle L R C F :=
  .of_bounds (h.pos.trans hBC) (fun x y => (h.size x y).trans hBC)
    (fun x z hxz y => (h.xinc x z hxz y).trans (mul_le_mul_of_nonneg_right hBC (sub_nonneg.mpr (L.mono hxz))))
    (fun y w hyw x => (h.yinc y w hyw x).trans (mul_le_mul_of_nonneg_right hBC (sub_nonneg.mpr (R.mono hyw))))
    (fun x z hxz y w hyw => (h.mixed x z hxz y w hyw).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (sub_nonneg.mpr (L.mono hxz)))
        (sub_nonneg.mpr (R.mono hyw))))

theorem Rectangle.const (L R : StieltjesFunction Level) (k : ℝ) :
    Rectangle L R |k| (fun _ _ => k) :=
  .of_bounds (abs_nonneg _) (fun _ _ => le_rfl)
    (fun _ _ h _ => by rw [sub_self,abs_zero]; exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (L.mono h)))
    (fun _ _ h _ => by rw [sub_self,abs_zero]; exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (R.mono h)))
    (fun _ _ h _ _ h' => by
      simp only [sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (L.mono h))) (sub_nonneg.mpr (R.mono h')))

theorem Rectangle.add (hF : Rectangle L R B F) (hG : Rectangle L R C G) :
    Rectangle L R (B+C) (fun x y => F x y+G x y) := by
  refine .of_bounds (add_nonneg hF.pos hG.pos)
    (fun x y => (abs_add_le _ _).trans (add_le_add (hF.size x y) (hG.size x y))) ?_ ?_ ?_
  · intro x z hxz y
    rw [show F z y+G z y-(F x y+G x y)=(F z y-F x y)+(G z y-G x y) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hF.xinc x z hxz y) (hG.xinc x z hxz y))
  · intro y w hyw x
    rw [show F x w+G x w-(F x y+G x y)=(F x w-F x y)+(G x w-G x y) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hF.yinc y w hyw x) (hG.yinc y w hyw x))
  · intro x z hxz y w hyw
    rw [show F z w+G z w-(F z y+G z y)-(F x w+G x w-(F x y+G x y)) =
      (F z w-F z y-(F x w-F x y))+(G z w-G z y-(G x w-G x y)) by ring,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hF.mixed x z hxz y w hyw) (hG.mixed x z hxz y w hyw))

theorem Rectangle.neg (hF : Rectangle L R B F) : Rectangle L R B (fun x y => -F x y) := by
  refine .of_bounds hF.pos (fun x y => by simpa only [abs_neg] using hF.size x y) ?_ ?_ ?_
  · intro x z hxz y
    rw [show -F z y - -F x y = -(F z y-F x y) by ring,abs_neg]
    exact hF.xinc x z hxz y
  · intro y w hyw x
    rw [show -F x w - -F x y = -(F x w-F x y) by ring,abs_neg]
    exact hF.yinc y w hyw x
  · intro x z hxz y w hyw
    rw [show -F z w- -F z y-(-F x w- -F x y) = -(F z w-F z y-(F x w-F x y)) by ring,abs_neg]
    exact hF.mixed x z hxz y w hyw

theorem Rectangle.sub (hF : Rectangle L R B F) (hG : Rectangle L R C G) :
    Rectangle L R (B+C) (fun x y => F x y-G x y) :=
  by simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem Rectangle.const_mul (hF : Rectangle L R B F) (k : ℝ) :
    Rectangle L R (|k| * B) (fun x y => k*F x y) := by
  refine .of_bounds (mul_nonneg (abs_nonneg _) hF.pos)
    (fun x y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hF.size x y) (abs_nonneg _)) ?_ ?_ ?_
  · intro x z hxz y
    rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.xinc x z hxz y) (abs_nonneg _)
  · intro y w hyw x
    rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF.yinc y w hyw x) (abs_nonneg _)
  · intro x z hxz y w hyw
    rw [show k*F z w-k*F z y-(k*F x w-k*F x y) = k*(F z w-F z y-(F x w-F x y)) by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hF.mixed x z hxz y w hyw) (abs_nonneg k)).trans_eq (by ring)

theorem Rectangle.sum {I : Type*} (s : Finset I) (K : I → Level → Level → ℝ) (c : I → ℝ)
    (h : ∀ i∈s, Rectangle L R (c i) (K i)) :
    Rectangle L R (∑ i∈s,c i) (fun x y => ∑ i∈s,K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,abs_zero] using Rectangle.const L R 0
  | @insert i s hi ih =>
    have he := (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi] using he

theorem abs_mul_sub_mul_le (a b c d : ℝ) :
    |a*b-c*d|≤|a-c| * |b|+|c| * |b-d| := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))

set_option maxHeartbeats 1400000 in
theorem Rectangle.mul (hF : Rectangle L R B F) (hG : Rectangle L R C G) :
    Rectangle L R (4*B*C) (fun x y => F x y*G x y) := by
  have hBC := mul_nonneg hF.pos hG.pos
  have hCap : B*C≤4*B*C := by nlinarith only [hBC]
  refine .of_bounds (F := fun x y => F x y*G x y) (mul_nonneg (mul_nonneg (by norm_num) hF.pos) hG.pos) (fun x y => ?_) ?_ ?_ ?_
  · rw [abs_mul]
    exact (mul_le_mul (hF.size x y) (hG.size x y) (abs_nonneg _) hF.pos).trans hCap
  · intro x z hxz y
    let l := L z-L x
    have hl : 0≤l := sub_nonneg.mpr (L.mono hxz)
    refine (abs_mul_sub_mul_le ..).trans ((add_le_add
      (mul_le_mul (hF.xinc x z hxz y) (hG.size z y) (abs_nonneg _) (mul_nonneg hF.pos hl))
      (mul_le_mul (hF.size x y) (hG.xinc x z hxz y) (abs_nonneg _) hF.pos)).trans ?_)
    change B*l*C+B*(C*l)≤4*B*C*l
    nlinarith only [mul_nonneg hBC hl]
  · intro y w hyw x
    let r := R w-R y
    have hr : 0≤r := sub_nonneg.mpr (R.mono hyw)
    refine (abs_mul_sub_mul_le ..).trans ((add_le_add
      (mul_le_mul (hF.yinc y w hyw x) (hG.size x w) (abs_nonneg _) (mul_nonneg hF.pos hr))
      (mul_le_mul (hF.size x y) (hG.yinc y w hyw x) (abs_nonneg _) hF.pos)).trans ?_)
    change B*r*C+B*(C*r)≤4*B*C*r
    nlinarith only [mul_nonneg hBC hr]
  · intro x z hxz y w hyw
    let l := L z-L x
    let r := R w-R y
    have hl : 0≤l := sub_nonneg.mpr (L.mono hxz)
    have hr : 0≤r := sub_nonneg.mpr (R.mono hyw)
    have h :
        F z w*G z w-F z y*G z y-(F x w*G x w-F x y*G x y) =
        (F z w-F z y-(F x w-F x y))*G z w+
        (F x w-F x y)*(G z w-G x w)+
        (F z y-F x y)*(G z w-G z y)+
        F x y*(G z w-G z y-(G x w-G x y)) := by ring
    have h₁ : |(F z w-F z y-(F x w-F x y))*G z w| ≤ B*l*r*C := by
      rw [abs_mul]
      exact mul_le_mul (hF.mixed x z hxz y w hyw) (hG.size z w) (abs_nonneg _) (mul_nonneg (mul_nonneg hF.pos hl) hr)
    have h₂ : |(F x w-F x y)*(G z w-G x w)| ≤ B*r*(C*l) := by
      rw [abs_mul]
      exact mul_le_mul (hF.yinc y w hyw x) (hG.xinc x z hxz w) (abs_nonneg _) (mul_nonneg hF.pos hr)
    have h₃ : |(F z y-F x y)*(G z w-G z y)| ≤ B*l*(C*r) := by
      rw [abs_mul]
      exact mul_le_mul (hF.xinc x z hxz y) (hG.yinc y w hyw z) (abs_nonneg _) (mul_nonneg hF.pos hl)
    have h₄ : |F x y*(G z w-G z y-(G x w-G x y))| ≤ B*(C*l*r) := by
      rw [abs_mul]
      exact mul_le_mul (hF.size x y) (hG.mixed x z hxz y w hyw) (abs_nonneg _) hF.pos
    rw [h]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)).trans_eq (by dsimp only [l,r]; ring)

theorem Rectangle.leftOnly {f : Level → ℝ} (h : Change L B f) :
    Rectangle L R B (fun x _ => f x) :=
  .of_bounds h.pos (fun x _ => h.size x) (fun x y hxy _ => h.inc x y hxy)
    (fun y z hyz _ => by
      rw [sub_self,abs_zero]
      exact mul_nonneg h.pos (sub_nonneg.mpr (R.mono hyz)))
    (fun x y hxy z w hzw => by
      simp only [sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg h.pos (sub_nonneg.mpr (L.mono hxy))) (sub_nonneg.mpr (R.mono hzw)))

theorem Rectangle.rightOnly {f : Level → ℝ} (h : Change R B f) :
    Rectangle L R B (fun _ y => f y) :=
  .of_bounds h.pos (fun _ y => h.size y)
    (fun x y hxy _ => by
      rw [sub_self,abs_zero]
      exact mul_nonneg h.pos (sub_nonneg.mpr (L.mono hxy)))
    (fun y z hyz _ => h.inc y z hyz)
    (fun x y hxy z w hzw => by
      rw [sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg h.pos (sub_nonneg.mpr (L.mono hxy))) (sub_nonneg.mpr (R.mono hzw)))

end
end SKSharp.Moving
