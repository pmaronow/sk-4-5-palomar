module
public import HeatTwoCombPrice

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

variable {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {g : Z → (O → Configuration D.N) → ℝ} {t : Z → Level} {γ : Z × Times → Times}
    {q : Level} {l₀ : List (Name O × ClockLevel)} {C K : ℝ}

theorem frame_child_size (hf : Frame R.tree p A a b S T) (r : Fin k) :
    (T r).size ≤ R.tree.size := by
  rw [hf.plug]
  refine le_trans ?_ (S.size_le_plug _)
  have h : (T r).size ≤ ∑ j, (T j).size :=
    Finset.single_le_sum (f:=fun j => (T j).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  rw [CompactTree.size,size_indexedForest]
  omega

theorem draws_cap (m : ℕ) (ds : List Draw) (h : ∀ d∈ds,d.degree≤ m) :
    0≤(ds.map Draw.coefficientCap).prod ∧
    (ds.map Draw.coefficientCap).prod ≤ (1+3*(1+(m:ℝ)))^ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have h₂ : 0≤d.coefficientCap := by cases d <;> simp only [Draw.coefficientCap] <;> positivity
    have h₃ := h d List.mem_cons_self
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    refine ⟨mul_nonneg h₂ h₀,mul_le_mul ?_ h₁ h₀ (by positivity)⟩
    cases d with
    | join p k =>
      have hk : (k:ℝ)≤ m := Nat.cast_le.mpr h₃
      rw [Draw.coefficientCap,max_le_iff,abs_eq_max_neg]
      constructor
      · linarith
      rcases le_total (1-(k:ℝ)) (-(1-k:ℝ)) with he|he
      · rw [max_eq_right he]; linarith
      rw [max_eq_left he]
      linarith
    | _ => simp only [Draw.coefficientCap]; linarith

theorem cumulantRectangleCap_increasing (n : ℕ) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    cumulantRectangleCap a n ≤ cumulantRectangleCap b n := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    have hn := cumulantRectangleCap_nonneg ha n
    have hn' := hn.trans ih
    rw [cumulantRectangleCap,cumulantRectangleCap]
    gcongr

def routePairCap (Q : CompactRow n) (m k j : ℕ) :=
  let β := Real.sqrt Q.scalarRate
  let u := scalarMovingSlopeCap β m m * 3
  4*((4:ℝ)^k*(1+3*(1+(m:ℝ)))^k)*cumulantRectangleCap (scalarArmRectangleCap u u) j

theorem panelCap_le (Q : CompactRow n) (I : Labels) (hR : R∈routes q l₀ A)
    (hf : Frame R.tree p A a b S T) (r s : Fin k) :
    panelCap Q I R (T r) (T s) ≤ routePairCap Q (A.size+2*l₀.length) l₀.length I.card := by
  obtain ⟨hM,he,hd⟩ := route_size hR
  obtain ⟨h₀,h₁⟩ := draws_cap _ _ hd
  rw [he] at h₁
  let β := Real.sqrt Q.scalarRate
  let m := A.size+2*l₀.length
  let F (j : ℕ) := scalarMovingSlopeCap β j j * 3
  have hF (j) : 0≤F j := mul_nonneg (scalarMovingSlopeCap_nonneg ..) (by norm_num)
  have hB (i) : F (T i).size ≤ F m := by
    have hl := (frame_child_size hf i).trans hM
    exact mul_le_mul_of_nonneg_right (scalarMovingSlopeCap_mono β hl hl) (by norm_num)
  have hv : scalarArmRectangleCap (F (T r).size) (F (T s).size) ≤ scalarArmRectangleCap (F m) (F m) :=
    max_le_max le_rfl (max_le_max (hB r) (max_le_max (hB s) (mul_le_mul (hB r) (hB s) (hF _) (hF _))))
  have hv₀ : 0 ≤ scalarArmRectangleCap (F (T r).size) (F (T s).size) :=
    zero_le_one.trans (one_le_scalarArmRectangleCap ..)
  dsimp only [panelCap,routePairCap]
  rw [he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by norm_num))
    (cumulantRectangleCap_increasing _ hv₀ hv) (cumulantRectangleCap_nonneg hv₀ _) (by positivity)

end
end SKSharp.Heat.Sites
