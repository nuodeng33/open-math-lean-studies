import JetLengthGeneration

namespace JetLength

variable {K B I J : Type} [Field K] [DecidableEq I]

def realize (v : J → B → I → K) : Law v (choice v) where
  read := observe v
  labels j := ⟨left (row v [j]), row v [j], row_mem v [j],rfl⟩
  unital := rfl
  multiplicative := observe_mul
  centered j b := by
    change left (row v [j]) vacuum b ∅ = 0
    rw [left_recovers]
    exact row_pure v [j] b ∅ (by simp)
  singleton j b i := by
    change left (row v [j]) vacuum b {i} = v j b i
    rw [left_recovers,row_single]

theorem observe_inj (v : J → B → I → K) : Function.Injective (observe v) := by
  intro x y he
  apply Subtype.ext
  rw [← (recover x).2, ← (recover y).2, he]

def recoverEquiv (v : J → B → I → K) : choice v ≃ₗ[K] profile v where
  toFun x := ⟨observe v x,(recover x).1⟩
  invFun f := ⟨left f.val, f.val, f.prop, rfl⟩
  left_inv x := Subtype.ext (recover x).2
  right_inv f := Subtype.ext (left_recovers f.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sharp (v : J → B → I → K) :
    Module.finrank K (choice v) = Module.finrank K (profile v) :=
  (recoverEquiv v).finrank_eq

end JetLength
