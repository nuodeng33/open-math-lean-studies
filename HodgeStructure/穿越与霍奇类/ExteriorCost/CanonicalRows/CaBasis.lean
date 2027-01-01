import CaTransport

namespace CanonicalRows

variable {V W K : Type} [Field K]

inductive Pairs (b : V → V → K) : ℕ → List V → Prop
  | nil : Pairs b 0 []
  | cons {n : ℕ} {v w : V} {l : List V} :
      b v w = 1 → (∀ z ∈ l, b v z = 0) → Pairs b n l → Pairs b (n+1) (v::w::l)

theorem pair_length {b : V → V → K} {m : ℕ} {x : List V} (h : Pairs b m x) :
    x.length = 2*m := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_cons,ih]; omega

theorem pf_one {b : V → V → K} {m : ℕ} {x : List V} (h : Pairs b m x) :
    pf b m x = 1 := by
  induction h with
  | nil => rfl
  | cons z orth _ ih =>
    rw [pf,minor,List.nil_append,z,ih,minor_zero _ _ _ _ _ orth,one_smul,sub_zero]

end CanonicalRows
