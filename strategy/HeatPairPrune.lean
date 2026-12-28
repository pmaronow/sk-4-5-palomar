module
public import HeatGridRetained
public import HeatPruneGeometry
public import RowWeight

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X : Type}

abbrev retainedLabels (keep : X → Prop) (h : ℕ) (A : Tree X h) := (labels h A).filter keep

theorem mem_retainedLabels (keep : X → Prop) (h : ℕ) (A : Tree X h) (x : X) :
    x ∈ retainedLabels keep h A ↔ x ∈ labels h A ∧ keep x := mem_filter

theorem retainedLabels_cons (keep : X → Prop) (h : ℕ) (B : Tree X h) (A : Tree X (h+1)) :
    retainedLabels keep (h+1) (B ::ₘ A) = retainedLabels keep h B + retainedLabels keep (h+1) A := by
  simp only [retainedLabels,labels,cons_bind,filter_add]

theorem retainedLabels_le_of_child (keep : X → Prop) {h : ℕ} {B : Tree X h} {A : Tree X (h+1)} (hB : B ∈ A) :
    retainedLabels keep h B ≤ retainedLabels keep (h+1) A := by
  rw [← cons_erase hB,retainedLabels_cons]
  exact le_add_right _ _

theorem prune_empty_of_retained_empty (keep : X → Prop) (h : ℕ) (A : Tree X h)
    (ha : retainedLabels keep h A = 0) : prune keep h A = 0 := by
  induction h with
  | zero => exact ha
  | succ h ih =>
    change (A.map (prune keep h)).filter (· ≠ 0) = 0
    have he : A.map (prune keep h) = A.map (fun _ => (0:Tree X h)) := by
      apply Multiset.map_congr rfl
      intro B hB
      apply ih
      exact nonpos_iff_eq_zero.mp (ha ▸ retainedLabels_le_of_child keep hB)
    rw [he,filter_map]
    simp

theorem twig_ne_zero (x : X) (h : ℕ) : Signed.twig x h ≠ 0 := by
  cases h <;> exact cons_ne_zero

theorem prune_single (keep : X → Prop) (x : X) (h : ℕ) (A : Tree X h)
    (hx : retainedLabels keep h A = x ::ₘ 0) : prune keep h A = twig x h := by
  induction h with
  | zero => exact hx
  | succ h ih =>
    have hx' : x ∈ retainedLabels keep (h+1) A := hx.symm ▸ mem_cons_self ..
    obtain ⟨hxl,hxk⟩ := mem_filter.mp hx'
    obtain ⟨B,hB,hxlB⟩ := mem_bind.mp hxl
    have hretB : retainedLabels keep h B = x ::ₘ 0 := by
      apply le_antisymm (hx ▸ retainedLabels_le_of_child keep hB)
      exact singleton_le.mpr (mem_filter.mpr ⟨hxlB,hxk⟩)
    let V := A.erase B
    have he : B ::ₘ V = A := cons_erase hB
    rw [← he,retainedLabels_cons,hretB] at hx
    have hretV : retainedLabels keep (h+1) V = 0 :=
      add_left_cancel (hx.trans (add_zero _).symm)
    have hV : trim (prune keep h) V = 0 := prune_empty_of_retained_empty keep (h+1) V hretV
    rw [← he,prune,trim_cons,ih B hretB,hV,graft,ite_eq_right (twig_ne_zero x h)]
    rfl

theorem retained_pair (x y : X) (hxy : x≠y) (h : ℕ) (A : Tree X h)
    (hx : (labels h A).count x = 1) (hy : (labels h A).count y = 1) :
    retainedLabels (fun z => z=x ∨ z=y) h A = x ::ₘ y ::ₘ 0 := by
  ext z
  by_cases hzx : z=x
  · subst z
    simp [retainedLabels,hxy,hx]
  by_cases hzy : z=y
  · subst z
    simp [retainedLabels,hxy.symm,hy]
  simp [retainedLabels,hzx,hzy]

private theorem retained_first {keep : X → Prop} {h : ℕ} {B : Tree X h} {x y : X}
    (_hxy : x≠y) (hle : retainedLabels keep h B ≤ x ::ₘ y ::ₘ 0)
    (hx : x ∈ retainedLabels keep h B) (hy : y ∉ retainedLabels keep h B) :
    retainedLabels keep h B = x ::ₘ 0 := by
  have hsmall : retainedLabels keep h B ≤ x ::ₘ 0 := by
    rw [cons_swap] at hle
    exact (le_cons_of_notMem hy).mp hle
  exact le_antisymm hsmall (singleton_le.mpr hx)

private theorem retained_both {S : Multiset X} {x y : X} (hxy : x≠y)
    (hle : S ≤ x ::ₘ y ::ₘ 0) (hx : x∈S) (hy : y∈S) : S = x ::ₘ y ::ₘ 0 := by
  apply le_antisymm hle
  have he : x ::ₘ S.erase x = S := cons_erase hx
  rw [← he]
  exact cons_le_cons _ (singleton_le.mpr ((mem_erase_of_ne hxy.symm).mpr hy))

theorem PairAt.prune_pair_grid {x y : X} {h j : ℕ} {A : Tree X h}
    (hp : PairAt x y h A j) (hxy : x≠y) (hj : 0<j)
    (hret : retainedLabels (fun z => z=x ∨ z=y) h A = x ::ₘ y ::ₘ 0) (q : ℕ → ClockLevel) :
    ∃ t : GridTree X h, t.expand = Signed.prune (fun z => z=x ∨ z=y) h A ∧
      t.compact q = .fork (q j) (.cons (CompactTree.twig x) (.cons (CompactTree.twig y) .nil)) := by
  let keep := fun z => z=x ∨ z=y
  change retainedLabels keep h A = x ::ₘ y ::ₘ 0 at hret
  induction hp with
  | terminal => exact (Nat.lt_irrefl _ hj).elim
  | @split h A hx hy hd =>
    obtain ⟨B,hB,hxB⟩ := mem_bind.mp hx
    obtain ⟨C,hC,hyC⟩ := mem_bind.mp hy
    have hB_y : y ∉ labels h B := fun h => hd B hB ⟨hxB,h⟩
    have hC_x : x ∉ labels h C := fun h => hd C hC ⟨h,hyC⟩
    have hCB : C≠B := fun h => hB_y (h ▸ hyC)
    have hC' : C ∈ A.erase B := (mem_erase_of_ne hCB).mpr hC
    let U := (A.erase B).erase C
    have he : B ::ₘ C ::ₘ U = A := by rw [show C ::ₘ U = A.erase B from cons_erase hC',cons_erase hB]
    have hretB : retainedLabels keep h B = x ::ₘ 0 :=
      retained_first hxy (hret ▸ retainedLabels_le_of_child keep hB)
        ((mem_retainedLabels keep h B x).mpr ⟨hxB,Or.inl rfl⟩)
        (fun hh => hB_y ((mem_retainedLabels keep h B y).mp hh).1)
    have hretC : retainedLabels keep h C = y ::ₘ 0 := by
      apply retained_first hxy.symm ?_ ((mem_retainedLabels keep h C y).mpr ⟨hyC,Or.inr rfl⟩)
        (fun hh => hC_x ((mem_retainedLabels keep h C x).mp hh).1)
      rw [cons_swap]
      exact hret ▸ retainedLabels_le_of_child keep hC
    have hretU : retainedLabels keep (h+1) U = 0 := by
      have hh := hret
      rw [← he,retainedLabels_cons,retainedLabels_cons,hretB,hretC,cons_add,zero_add,cons_add,zero_add] at hh
      exact (cons_inj_right _).mp ((cons_inj_right _).mp hh)
    have hprB := prune_single keep x h B hretB
    have hprC := prune_single keep y h C hretC
    have hprU : trim (Signed.prune keep h) U = 0 := prune_empty_of_retained_empty keep (h+1) U hretU
    let K : GridTree X (h+1) := .fork (.cons (GridTree.twig x h) (.cons (GridTree.twig y h) .nil))
    refine ⟨K,?_,?_⟩
    · change GridTree.expand K = Signed.prune keep (h+1) A
      rw [← he,Signed.prune,trim_cons,trim_cons,hprB,hprC,hprU]
      simp only [graft,ite_eq_right (twig_ne_zero x h),ite_eq_right (twig_ne_zero y h)]
      change GridTree.expand (GridTree.twig x h) ::ₘ GridTree.expand (GridTree.twig y h) ::ₘ 0 = _
      rw [GridTree.expand_twig,GridTree.expand_twig]
    · change CompactTree.fork (q (h+1))
        (.cons (GridTree.compact q (GridTree.twig x h)) (.cons (GridTree.compact q (GridTree.twig y h)) .nil)) = _
      rw [GridTree.compact_twig,GridTree.compact_twig]
  | @common h j B A hp hA ih =>
    have hB := hp.mem
    have hx : x ∈ retainedLabels keep h B := (mem_retainedLabels keep h B x).mpr ⟨hB.1,Or.inl rfl⟩
    have hy : y ∈ retainedLabels keep h B := (mem_retainedLabels keep h B y).mpr ⟨hB.2,Or.inr rfl⟩
    have hretB : retainedLabels keep h B = x ::ₘ y ::ₘ 0 :=
      retained_both hxy (hret ▸ retainedLabels_le_of_child keep (mem_cons_self B A)) hx hy
    rw [retainedLabels_cons,hretB] at hret
    have hretA : retainedLabels keep (h+1) A = 0 := add_left_cancel (hret.trans (add_zero _).symm)
    obtain ⟨t,ht,hcomp⟩ := ih hj hretB
    have hne : Signed.prune keep h B ≠ 0 := by
      intro h0
      have hi : x∈labels h (Signed.prune keep h B) := by rw [labels_prune]; exact hx
      rw [h0,labels_zero] at hi
      exact notMem_zero _ hi
    have hpA : trim (Signed.prune keep h) A = 0 := prune_empty_of_retained_empty keep (h+1) A hretA
    refine ⟨.delay t 1,?_,hcomp⟩
    change GridTree.expand t ::ₘ 0 = Signed.prune keep (h+1) (B ::ₘ A)
    rw [Signed.prune,trim_cons,graft,ite_eq_right hne,hpA,ht]

theorem PairAt.charge_le {x y : X} {h j : ℕ} {A : Tree X h} (hp : PairAt x y h A j)
    (hj : 0<j) (hLive : Live h A) (f : ℕ → ℝ) (hf : ∀ k, 0≤f k) :
    f (j-1) ≤ charge f h A := by
  induction hp with
  | terminal => omega
  | @split h A hx hy hs =>
    have hCard : 2 ≤ A.card := by
      obtain ⟨B,hB,hxB⟩ := mem_bind.mp hx
      obtain ⟨C,hC,hyC⟩ := mem_bind.mp hy
      have hCB : C≠B := fun e => hs B hB ⟨hxB,e ▸ hyC⟩
      have hCA : C∈A.erase B := (mem_erase_of_ne hCB).mpr hC
      have hp := card_pos.mpr (fun e => notMem_zero C (e ▸ hCA))
      have he := card_erase_add_one hB
      omega
    have hc : (2:ℝ) ≤ A.card := by exact_mod_cast hCard
    rw [show h+1-1=h by omega,Signed.charge]
    have hs' : 0 ≤ (A.map (charge f h)).sum :=
      sum_nonneg (fun v hv => by
        obtain ⟨B,hB,rfl⟩ := mem_map.mp hv
        exact charge_nonneg f hf (hLive.2 B hB))
    nlinarith [mul_nonneg (show 0≤(A.card:ℝ)-2 by linarith) (hf h)]
  | @common h j B A hp hA ih =>
    have hB := ih hj (hLive.2 B (mem_cons_self B A))
    have hSum : 0 ≤ (A.map (charge f h)).sum :=
      sum_nonneg (fun v hv => by
        obtain ⟨C,hC,rfl⟩ := mem_map.mp hv
        exact charge_nonneg f hf (hLive.2 C (mem_cons_of_mem hC)))
    rw [Signed.charge,map_cons,sum_cons]
    have hcard : (1:ℝ) ≤ ((B ::ₘ A).card:ℝ) := by simp
    have hh := mul_nonneg (sub_nonneg.mpr hcard) (hf h)
    linarith

end
end SKSharp.Heat
