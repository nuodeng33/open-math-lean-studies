import SymCostLower

namespace SymCost
open Finset

variable {n b A B r s k : ℕ} {P : Finset (Fin n)}

noncomputable def plus (P : Finset (Fin n)) := P.toList.map peak
noncomputable def minus (P : Finset (Fin n)) := Pᶜ.toList.map (fun j => -peak j)

def repeatRows (p : ℕ) (rows : List (Vec n)) := (List.replicate p rows).flatten

def adjust (u v : ℕ) : List (Vec n) :=
  List.replicate (u-v) (fun _ => 1) ++ List.replicate (v-u) (fun _ => -1)

def vector (P : Finset (Fin n)) : Vec n := fun i => if i ∈ P then 1 else -1

@[simp] theorem cost_append (a b : List (Vec n)) (i : Fin n) :
    cost (a++b) i = cost a i + cost b i := by simp [cost]

@[simp] theorem cost_replicate (k : ℕ) (v : Vec n) (i : Fin n) :
    cost (List.replicate k v) i = k * v i := by simp [cost, nsmul_eq_mul]

@[simp] theorem repeat_length (p : ℕ) (rows : List (Vec n)) :
    (repeatRows p rows).length = p*rows.length := by
  simp [repeatRows,List.length_flatten]

@[simp] theorem repeat_cost (p : ℕ) (rows : List (Vec n)) (i : Fin n) :
    cost (repeatRows p rows) i = p * cost rows i := by
  simp [repeatRows,cost,List.sum_flatten,nsmul_eq_mul]

theorem repeat_light {rows : List (Vec n)} (h : ∀ x ∈ rows, Light b x) (p : ℕ) :
    ∀ x ∈ repeatRows p rows, Light b x := by
  intro x hx
  obtain ⟨l,hl,hlx⟩ := List.mem_flatten.mp hx
  rw [(List.mem_replicate.mp hl).2] at hlx
  exact h _ hlx

theorem plus_light (hn : n ≤ b) (P : Finset (Fin n)) :
    ∀ x ∈ plus P, Light b x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact light_peak hn i

theorem minus_light (hn : n ≤ b) (P : Finset (Fin n)) :
    ∀ x ∈ minus P, Light b x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact light_neg (light_peak hn i)

theorem adjust_light (hb : 0 < b) (u v : ℕ) :
    ∀ x ∈ adjust (n := n) u v, Light b x := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · rw [(List.mem_replicate.mp h).2]
    exact light_one hb
  · rw [(List.mem_replicate.mp h).2]
    exact light_neg (light_one hb)

theorem vector_light (P : Finset (Fin n)) (s : ℕ) :
    ∀ x ∈ List.replicate s (vector P), Bounded x := by
  intro x hx
  rw [(List.mem_replicate.mp hx).2]
  intro i
  unfold vector
  split <;> norm_num

theorem plus_cost (P : Finset (Fin n)) (i : Fin n) :
    cost (plus P) i = (if i ∈ P then 2 else 0) - (#P : ℚ) := by
  unfold cost plus
  rw [List.map_map,sum_map_toList]
  change (∑ j ∈ P, ((if i = j then (2:ℚ) else 0) - 1)) = _
  rw [sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, mul_one]

theorem minus_cost (P : Finset (Fin n)) (i : Fin n) :
    cost (minus P) i = (#Pᶜ : ℚ) - (if i ∈ Pᶜ then 2 else 0) := by
  unfold cost minus
  rw [List.map_map,sum_map_toList]
  change (∑ j ∈ Pᶜ, -((if i = j then (2:ℚ) else 0) - 1)) = _
  rw [sum_neg_distrib, sum_sub_distrib,sum_ite_eq,sum_const,nsmul_eq_mul,mul_one,neg_sub]

theorem adjust_cost (u v : ℕ) (i : Fin n) :
    cost (adjust u v) i = (u : ℚ)-v := by
  rw [adjust,cost_append,cost_replicate,cost_replicate]
  rcases le_total u v with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h];ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h];ring

end SymCost
