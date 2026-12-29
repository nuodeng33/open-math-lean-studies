import DyadExtend

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {x : ℕ → G}

theorem forced_distinct (hx : Chain x) (h : x 0 ≠ 0) : Function.Injective x := by
  intro m n e
  have hpow : (2:ℕ)^(m+1) = 2^(n+1) := by rw [←exactOrder hx h m,e,exactOrder hx h n]
  exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow)

theorem finite_first [Finite G] (hx : Chain x) : x 0 = 0 := by
  by_contra h
  let : Finite ℕ := Finite.of_injective _ (forced_distinct hx h)
  exact not_finite ℕ

theorem finite_all [Finite G] (hx : Chain x) (n : ℕ) : x n = 0 := by
  induction n with
  | zero => exact finite_first hx
  | succ n ih =>
    let z := fun i => x (n+1+i)
    have e : Chain z := by
      constructor
      · exact (hx.step n).trans ih
      · intro i
        simpa only [z, Nat.add_assoc] using hx.step (n+1+i)
    exact finite_first e

theorem finite_target [Finite H] (hx : Chain x) (f : G →+ H) (n : ℕ) :
    f (x n) = 0 := finite_all (signal hx f) n

theorem finite_values (hx : Chain x) (f : G →+ H) (hf : Set.Finite (Set.range f))
    (n : ℕ) : f (x n) = 0 := by
  let : Finite f.range := hf
  exact congrArg Subtype.val (finite_target hx f.rangeRestrict n)

end Dyad
