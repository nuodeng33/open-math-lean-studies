import DawnCoeff
import TwinTables

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h : ℕ} [NeZero h]

abbrev trio := Option (Fin 2)
def trioSpace (h : ℕ) (b : Bool) :=
  relations (opposite (scheme 3 1 1 1 b 2)) (law h)
def trioWords (a : trio → ZMod h → ℤ) : trio → ℤ[X] := fun i => word (a i)

theorem action_read (b : Bool) :
    raw (axis 1) ((3:ℕ):ℤ[X]) 1 b = actionPoly b := by
  cases b <;> simp [raw,axis,actionPoly] <;> ring

omit [NeZero h] in
theorem trio_eq (b : Bool) (v : trio → ℤ[X]) :
    v ∈ trioSpace h b ↔ X^h+1 ∣
      (v (some 0)-v none)*((X+1)^2+actionPoly b*2) + (v (some 1)-v none)*actionPoly b := by
  unfold trioSpace
  rw [opposite_space]
  change read (scheme 3 1 1 1 b 2) (fun i => v (some i)-v none) ∈ law h ↔ _
  unfold scheme
  rw [action_read]
  simp [read,powers,Fin.sum_univ_two,axis,law,Ideal.mem_span_singleton]

theorem legal_trio (hh : Odd h) (b : Bool) (a : trio → ZMod h → ℤ)
    (ha : ∀ i, shortWord (a i)) :
    trioWords a ∈ trioSpace h b ↔ ∀ i, a i = a none := by
  rw [trio_eq]
  constructor
  · intro he
    obtain ⟨hu,hv⟩ := pulse_eq hh (ha (some 0)) (ha (some 1)) (ha none) b he
    intro i
    cases i with
    | none => rfl
    | some j =>
      have hj : j = 0 ∨ j = 1 := by revert j; decide
      rcases hj with rfl|rfl
      · exact hu
      · exact hv
  · intro h
    simp [trioWords,h]

theorem trio_test {n : ℕ} (hn : 4 ≤ n) (b : Bool) (a : trio → ZMod (3^n) → ℤ)
    (ha : ∀ i, shortWord (a i)) :
    let K := trioSpace (3^n) b
    trioWords a ∈ localRows K 2 ↔ (∀ i, a i = a none) ∧
      word (a none) ∈ pair ((X+1)^2) (actionPoly b) := by
  have ht := both_test (p:=3) (q:=1) (k:=1) (d:=1) Nat.prime_three (by decide)
    (by decide) (by decide) hn b 2
  rw [one_mul,action_read] at ht
  have hl := legal_trio ((by decide : Odd 3).pow) b a ha
  intro K
  constructor
  · intro hu
    have hle : localRows K 2 ≤ K := Submodule.span_le.mpr fun _ h => h.1
    have hv : trioWords a ∈ K := hle hu
    refine ⟨hl.mp hv,?_⟩
    simpa only [trioWords,axis,pow_one] using (ht _ hv).mp hu
  · rintro ⟨ha,hb⟩
    apply (ht _ (hl.mpr ha)).mpr
    simpa only [trioWords,axis,pow_one] using hb

end
end LocalArity
