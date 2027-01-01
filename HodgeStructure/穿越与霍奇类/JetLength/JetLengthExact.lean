import JetLengthBase

namespace JetLength

open Module
variable {K B I J : Type} [Field K] [DecidableEq I] [Fintype I] [Fintype B]

def attain (v : J → B → I → K) (n : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Ring Q) (_ : Algebra K Q) (_ : FiniteDimensional K Q),
    IsMulCommutative Q ∧ IsLocalRing Q ∧ Nonempty (Law v Q) ∧ finrank K Q = n

theorem price (v : J → B → I → K) (a : B) :
    IsLeast {n | attain v n} (finrank K (profile v)) := by
  constructor
  · exact ⟨↥(choice v),inferInstance,inferInstance,inferInstance,
      choice_commutes v,local_choice v a,⟨realize v⟩,sharp v⟩
  rintro n ⟨Q,r,s,t,_,_,⟨h⟩,rfl⟩
  exact algebra_bound h

omit [Fintype I] [Fintype B] in
theorem layers (v : J → B → I → K) {Q : Type} [Ring Q] [Algebra K Q]
    (law : Law v Q) (s : List J) :
    row v s ∈ component (levels (asModel law)) s.length := by
  let M := asModel law
  have h := move_word M s
  exact ⟨⟨word M s, (vanishing_iff _ _ _).mpr (zero_below h.1)⟩, h.2⟩

end JetLength
