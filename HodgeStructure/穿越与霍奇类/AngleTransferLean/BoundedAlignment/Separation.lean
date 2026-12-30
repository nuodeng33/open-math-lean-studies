import BoundedAlignment.Profiles

namespace BoundedAlignment

def clock : Nat := 332640

def joint (x y : Word) : Prop :=
  ∀ j : Nat, Nat.Coprime j clock → active x j = active y j

def approved (w : Word) : Bool :=
  let (m,z) := target (tag w)
  0 < m && clock%m == 0 && m%w.1 == 0 && m%z.1 == 0 &&
    (List.range m).all fun j => Nat.gcd j m != 1 || active w j == active z j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem inspected : population.all approved = true := by decide +kernel

theorem joint_tag {x y : Word} (h : joint x y) : tag x = tag y := by
  unfold tag
  rw [h 19 (by decide), h 23 (by decide), h 89 (by decide), h 419 (by decide)]

theorem active_target {x : Word} (hx : x ∈ population) :
    joint x (target (tag x)).2 := by
  have h := List.all_eq_true.mp inspected _ hx
  simp only [approved, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hm,hc⟩,hx'⟩,hy⟩,ha⟩ := h
  intro j hj
  let m := (target (tag x)).1
  have g : j.Coprime m := Nat.Coprime.coprime_dvd_right
    (Nat.dvd_of_mod_eq_zero hc) hj
  have g' : (j%m).gcd m = 1 := by
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact g.gcd_eq_one
  have h' := List.all_eq_true.mp ha (j%m) (List.mem_range.mpr (Nat.mod_lt j hm))
  rw [g'] at h'
  unfold active at h' ⊢
  rw [reading_mod j (Nat.dvd_of_mod_eq_zero hx'), reading_mod j (Nat.dvd_of_mod_eq_zero hy)] at h'
  simpa using h'

theorem four_bits {x y : Word} (hx : x ∈ population) (hy : y ∈ population) :
    tag x = tag y ↔ joint x y := by
  refine ⟨?_, joint_tag⟩
  intro h j hj
  rw [active_target hx j hj, active_target hy j hj, h]

theorem uniform {x : Word} (hx : x ∈ population) :
    ∀ y ∈ population, joint x y → reaches y (target (tag x)) := by
  intro y hy h
  rw [(four_bits hx hy).mpr h]
  exact (pointwise hy).2

def samples : List Word :=
    [(5,1,3,3,3),
     (7,2,4,4,4),
     (8,1,5,5,5),
     (9,1,5,5,7),
     (22,5,9,15,15),
     (12,1,3,10,10),
     (15,2,8,8,12),
     (16,5,7,10,10),
     (20,5,7,14,14),
     (24,3,13,15,17),
     (24,3,5,20,20),
     (40,7,17,28,28)]

set_option maxRecDepth 8192 in
theorem targets :
    (population.map tag).eraseDups.length = 12 ∧
    (population.all (fun w => let m := (target (tag w)).1
                              decide (6*m ≤ 504) && clock%(6*m) == 0)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem witnesses : samples ⊆ population ∧ (samples.map tag).Nodup := by
  decide +kernel

theorem minimum_size {k : Nat} (f : Word → Nat)
    (range : ∀ x ∈ population, f x < k)
    (exactly : ∀ x ∈ population, ∀ y ∈ population, f x = f y → joint x y) :
    12 ≤ k := by
  have pair : samples.Pairwise (fun x y => tag x ≠ tag y) :=
    List.pairwise_map.mp witnesses.2
  have distinct : (samples.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact pair.imp_of_mem fun hx hy ne e =>
      ne (joint_tag (exactly _ (witnesses.1 hx) _ (witnesses.1 hy) e))
  have sub : samples.map f ⊆ List.range k := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (range _ (witnesses.1 hx))
  have h := distinct.length_le_of_subset sub
  rw [List.length_range,List.length_map] at h
  exact h

theorem three_impossible (f : Word → Fin 8) :
    ¬ (∀ x ∈ population, ∀ y ∈ population, f x = f y → joint x y) := by
  intro h
  have le := minimum_size (fun x => (f x).val) (fun x _ => (f x).isLt)
    (fun x hx y hy e => h x hx y hy (Fin.ext e))
  exact (by decide : ¬ (12 ≤ 8)) le

end BoundedAlignment
