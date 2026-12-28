module
public import HeatGridShapes

@[expose] public section

open MeasureTheory Set Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

structure CompactGrid where
  weight : CompactWeights
  height : ℕ
  height_pos : 0 < height
  clock : ℕ → ClockLevel
  clock_one : clock 1 = 1
  clock_root : clock height = 0
  clock_antitone : Antitone clock
  clock_strict : ∀ j k, 0 < j → j < k → k ≤ height → clock k < clock j
  mass : ℕ → ℝ
  mass_one : mass 0 = 1
  left_mass : ∀ h, 0 < h → h ≤ height → weight.left (clock h) = mass h
  right_mass : ∀ h, 0 < h → h ≤ height → weight.right (clock h) = mass (h-1)
  integrable : ∀ f : ClockLevel → ℝ, Integrable f weight.free
  open_null : ∀ h, 0 < h → h ≤ height → weight.free (Ioo (clock (min (h+1) height)) (clock h)) = 0
  slice : ∀ h, h < height → ∀ f : ClockLevel → ℝ,
    (∫ q in Ioc (clock (min (h+2) height)) (clock (h+1)), f q ∂weight.free) =
      (mass h-mass (h+1))*f (clock (h+1))

namespace CompactGrid

variable (G : CompactGrid)

def lower (h : ℕ) : ClockLevel := G.clock (min (h+1) G.height)

theorem lower_zero : G.lower 0 = 1 := by
  have h := G.height_pos
  rw [lower,min_eq_left (by omega),G.clock_one]

theorem lower_here {h : ℕ} (hh : h < G.height) : G.lower h = G.clock (h+1) := by
  rw [lower,min_eq_left (by omega)]

theorem lower_succ_le (h : ℕ) : G.lower (h+1) ≤ G.lower h :=
  G.clock_antitone (min_le_min_right _ (by omega))

private theorem Ioc_Ioc (a b c : ClockLevel) (hab : a ≤ b) (hbc : b ≤ c) :
    Ioc b c ∪ Ioc a b = Ioc a c := by
  ext q
  simp only [mem_union,Set.mem_Ioc]
  constructor
  · exact fun h => h.elim (fun h => ⟨lt_of_le_of_lt hab h.1,h.2⟩) (fun h => ⟨h.1,h.2.trans hbc⟩)
  · intro h
    by_cases hq : b < q
    · exact Or.inl ⟨hq,h.2⟩
    · exact Or.inr ⟨h.1,le_of_not_gt hq⟩

private theorem Ioo_Ioc (a b c : ClockLevel) (hab : a ≤ b) (hbc : b < c) :
    Ioo b c ∪ Ioc a b = Ioo a c := by
  ext q
  simp only [mem_union,Set.mem_Ioo,Set.mem_Ioc]
  constructor
  · exact fun h => h.elim (fun h => ⟨lt_of_le_of_lt hab h.1,h.2⟩) (fun h => ⟨h.1,h.2.trans_lt hbc⟩)
  · intro h
    by_cases hq : b < q
    · exact Or.inl ⟨hq,h.2⟩
    · exact Or.inr ⟨h.1,le_of_not_gt hq⟩

theorem choose_shift (x : X) {h : ℕ} (hh : h < G.height) (t : CompactTree X)
    (ht : ∀ q cs, t = .fork q cs → G.lower h < q) (f : CompactTree X → ℝ) :
    CompactTree.choose G.weight x (G.lower (h+1)) t f = CompactTree.choose G.weight x (G.lower h) t f +
      (G.mass (h+1)-G.mass h)*f (CompactTree.branchAt (G.clock (h+1)) x t) := by
  let B := fun q => f (CompactTree.branchAt q x t)
  have hB := G.integrable B
  have hslice : (∫ q in Ioc (G.lower (h+1)) (G.lower h), B q ∂G.weight.free) =
      (G.mass h-G.mass (h+1))*B (G.clock (h+1)) := by
    rw [G.lower_here hh]
    exact G.slice h hh B
  have hle := G.lower_succ_le h
  have hd {c : ClockLevel} : Disjoint (Ioc (G.lower h) c) (Ioc (G.lower (h+1)) (G.lower h)) :=
    disjoint_left.mpr fun _ hm hn => hm.1.not_ge hn.2
  have hd' {c : ClockLevel} : Disjoint (Ioo (G.lower h) c) (Ioc (G.lower (h+1)) (G.lower h)) :=
    disjoint_left.mpr fun _ hm hn => hm.1.not_ge hn.2
  cases t with
  | leaf D =>
    have he := setIntegral_union (μ := G.weight.free) (f := B) (hd (c := 1)) measurableSet_Ioc hB.integrableOn hB.integrableOn
    rw [Ioc_Ioc _ _ _ hle (G.lower h).property.2,hslice] at he
    change f (.leaf (x ::ₘ D))-(∫ q in Ioc (G.lower (h+1)) 1, B q ∂G.weight.free) =
      (f (.leaf (x ::ₘ D))-(∫ q in Ioc (G.lower h) 1, B q ∂G.weight.free)) + (G.mass (h+1)-G.mass h)*B _
    rw [he]
    ring
  | fork q cs =>
    have he := setIntegral_union (μ := G.weight.free) (f := B) (hd' (c := q)) measurableSet_Ioc hB.integrableOn hB.integrableOn
    rw [Ioo_Ioc _ _ _ hle (ht q cs rfl),hslice] at he
    simp only [CompactTree.choose]
    change _ - (∫ q' in Ioo (G.lower (h+1)) q, B q' ∂G.weight.free) =
      (_ - (∫ q' in Ioo (G.lower h) q, B q' ∂G.weight.free)) + (G.mass (h+1)-G.mass h)*B _
    rw [he]
    ring

end CompactGrid

namespace GridTree

theorem compact_twig (q : ℕ → ClockLevel) (x : X) (n : ℕ) : compact q (twig x n) = CompactTree.twig x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem length_compactForest (q : ℕ → ClockLevel) : {h : ℕ} → (ts : GridForest X h) →
    length ts = (compactForest q ts).length
  | _, .nil => rfl
  | _, .cons t ts => by
    have ih := length_compactForest q ts
    simp only [length,expandForest,compactForest,CompactForest.length,List.length_cons] at *
    omega

theorem compact_forkIndex (q : ℕ → ClockLevel) {h : ℕ} (t : GridTree X h)
    {r : ClockLevel} {cs : CompactForest X} (ht : compact q t = .fork r cs) :
    ∃ p, 0 < p ∧ p ≤ h ∧ q p = r := by
  cases t with
  | leaf A => cases ht
  | @fork n ts =>
    have h := CompactTree.fork.inj ht
    exact ⟨n+1,Nat.zero_lt_succ _,le_rfl,h.1⟩
  | @delay n t k =>
    obtain ⟨p,hp,hP,hq⟩ := compact_forkIndex q t ht
    exact ⟨p,hp,hP.trans (Nat.le_add_right n k),hq⟩
termination_by structural t

private theorem choose_delay_step (a : ℕ → ℝ) (q : ℕ → ClockLevel) (x : X) {h : ℕ}
    (t : GridTree X h) (k : ℕ) (f : CompactTree X → ℝ) :
    choose a x (.delay t (k+1)) (fun s => f (compact q s)) =
      choose a x (.delay t k) (fun s => f (compact q s)) +
        (a (h+k+1)-a (h+k))*f (CompactTree.branchAt (q (h+k+1)) x (compact q t)) := by
  simp only [choose,compact,birthAlong,compactForest,CompactTree.branchAt]
  rw [compact_twig q x (h+k)]
  exact (add_assoc _ _ _).symm

theorem choose_compact_delay (G : CompactGrid) (x : X) {h : ℕ} (t : GridTree X h) (f : CompactTree X → ℝ)
    (hbase : choose G.mass x t (fun s => f (compact G.clock s)) =
      CompactTree.choose G.weight x (G.lower h) (compact G.clock t) f) (k : ℕ) (hk : h+k ≤ G.height) :
    choose G.mass x (.delay t k) (fun s => f (compact G.clock s)) =
      CompactTree.choose G.weight x (G.lower (h+k)) (compact G.clock t) f := by
  induction k with
  | zero => simpa only [choose,compact,birthAlong,add_zero,Nat.add_zero] using hbase
  | succ k ih =>
    have hK : h+k+1 ≤ G.height := by omega
    have hlt : h+k < G.height := by omega
    rw [choose_delay_step,ih (by omega)]
    have hTop (q : ClockLevel) (cs : CompactForest X) (he : compact G.clock t = .fork q cs) : G.lower (h+k) < q := by
      obtain ⟨p,hp,hph,hq⟩ := compact_forkIndex G.clock t he
      rw [G.lower_here hlt,← hq]
      exact G.clock_strict p (h+k+1) hp (by omega) hK
    exact (G.choose_shift x hlt (compact G.clock t) hTop f).symm

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
mutual
  theorem choose_compact (G : CompactGrid) (x : X) : {h : ℕ} → (t : GridTree X h) → h ≤ G.height →
      (f : CompactTree X → ℝ) →
      choose G.mass x t (fun s => f (compact G.clock s)) = CompactTree.choose G.weight x (G.lower h) (compact G.clock t) f
    | _, .leaf A, _, f => by simp [choose,compact,CompactTree.choose,G.lower_zero,G.mass_one]
    | _, @GridTree.fork _ n ts, hh, f => by
      have hn : n < G.height := by omega
      have hm : 0 < n+1 := Nat.zero_lt_succ _
      have hleft := G.left_mass (n+1) hm hh
      have hright := G.right_mass (n+1) hm hh
      have hlen : length ts = (compactForest G.clock ts).length := length_compactForest G.clock ts
      have hzero : (∫ r in Ioo (G.lower (n+1)) (G.clock (n+1)),
          f (CompactTree.branchAt r x (.fork (G.clock (n+1)) (compactForest G.clock ts))) ∂G.weight.free) = 0 := by
        have hz : G.weight.free (Ioo (G.lower (n+1)) (G.clock (n+1))) = 0 := G.open_null (n+1) hm hh
        rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
      simp only [choose,compact,compactForest,CompactTree.choose,hleft,hright,Nat.add_sub_cancel,hlen,hzero,sub_zero,compact_twig]
      have hF := chooseForest_compact G x ts hn.le (fun uf => f (.fork (G.clock (n+1)) uf))
      rw [G.lower_here hn] at hF
      rw [hF]
    | _, @GridTree.delay _ n t k, hh, f => by
      exact choose_compact_delay G x t f (choose_compact G x t (by omega) f) k hh

  theorem chooseForest_compact (G : CompactGrid) (x : X) : {h : ℕ} → (ts : GridForest X h) → h ≤ G.height →
      (f : CompactForest X → ℝ) →
      chooseForest G.mass x ts (fun us => f (compactForest G.clock us)) =
        CompactTree.chooseChildren G.weight x (G.lower h) (compactForest G.clock ts) f
    | _, .nil, _, _ => rfl
    | _, .cons t ts, hh, f => by
      simp only [chooseForest,compactForest,CompactTree.chooseChildren]
      rw [choose_compact G x t hh (fun u => f (.cons u (compactForest G.clock ts))),
        chooseForest_compact G x ts hh (fun us => f (.cons (compact G.clock t) us))]
end

theorem run_compact (G : CompactGrid) {h : ℕ} (xs : List X) (t : GridTree X h) (hh : h ≤ G.height)
    (f : CompactTree X → ℝ) :
    run G.mass xs t (fun s => f (compact G.clock s)) = CompactTree.run G.weight (G.lower h) xs (compact G.clock t) f := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [run,CompactTree.run,ih]
    exact choose_compact G x t hh (fun u => CompactTree.run G.weight (G.lower h) xs u f)

end GridTree
end
end SKSharp.Heat
