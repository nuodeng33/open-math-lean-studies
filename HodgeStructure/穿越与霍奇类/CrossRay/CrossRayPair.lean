import CrossRayBlocks

namespace CrossRay

def scale (a : Kind) (k : ℕ) (t : Triple) : Triple :=
  ⟨k*t.e % index a, k*t.x % total a, k*t.y % total a⟩

def head (a : Kind) := Triple.mk 1 (index a - 1) (total a - 1)

theorem orbit (a : Kind) :
    (basis a).map (fun k => scale a k (head a)) =
    [head a, Triple.mk (index a - 1) 1 (index a+1),
     Triple.mk 1 (total a - 1) (index a - 1),
     Triple.mk (index a - 1) (index a+1) 1] := by
  cases a <;> decide

theorem all_hit (a : Kind) :
    ∀ k ∈ basis a, scale a k (head a) ∈ setOfFour a := by
  cases a <;> decide

theorem got (a : Kind) {k : ℕ} (h : Nat.gcd k (total a) = 1) (b : k < total a) :
    action a (scale a k (head a)) := by
  refine (selected a (all_hit a k ?_)).2
  rw [← primitive]
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr b,by simp [h]⟩

def tangent (a : Kind) (r : ℕ) :=
    ((index a-1)*(index a-1)*r) % total a

theorem shift (a : Kind) {r : ℕ} (h : r ∈ turns a) :
    r = Nat.gcd (total a) r ∧ tangent a r = r := by
  have d := (axis a r h).1
  have lt : r < total a := by
    have t : ∀ s ∈ turns a, s < total a := by cases a <;> decide
    exact t _ h
  refine ⟨d,?_⟩
  unfold tangent
  rw [Nat.mul_mod,phase,Nat.one_mul,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem output (a : Kind) (m : ℕ) (hm : 0 < m) :
    (∀ k < total a, Nat.gcd k (total a) = 1 → action a (scale a k (head a))) ∧
    (∀ r ∈ turns a, tangent a r = r) ∧
    (¬ ∃ js, Regular m (branch a) js ∧ js.sum ≤ m*coverDegree a) := by
  exact ⟨fun _ b h => got a h b,fun _ h => (shift a h).2,vanish a hm⟩

end CrossRay
