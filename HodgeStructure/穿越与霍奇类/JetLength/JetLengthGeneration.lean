import JetLengthImage

namespace JetLength

variable {K B I J : Type} [Field K] [DecidableEq I]

def choice (v : J → B → I → K) : Subalgebra K (Module.End K (Faces B I K)) where
  carrier := {T | ∃ f ∈ profile v, left f = T}
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,Submodule.add_mem _ hf hg,map_add _ _ _⟩
  one_mem' := ⟨vacuum, row_mem v [], left_vacuum⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨blend f g,closed_blend hf hg,left_mul f g⟩
  algebraMap_mem' r := by
    refine ⟨r • vacuum,Submodule.smul_mem _ _ (row_mem v []),?_⟩
    rw [map_smul,left_vacuum,Algebra.algebraMap_eq_smul_one]

instance choice_commutes (v : J → B → I → K) : IsMulCommutative (choice v) := by
  apply IsMulCommutative.of_setLike_mul_comm
  rintro _ ⟨f,_,rfl⟩ _ ⟨g,_,rfl⟩
  rw [← left_mul, ← left_mul, blend_swap]

def observe (v : J → B → I → K) : choice v →ₗ[K] Faces B I K where
  toFun T := T.val vacuum
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem recover {v : J → B → I → K} (x : choice v) :
    observe v x ∈ profile v ∧ left (observe v x) = x.val := by
  obtain ⟨f,hf,h⟩ := x.prop
  have he : observe v x = f := by
    change x.val vacuum = f
    rw [← h, left_recovers]
  rw [he]
  exact ⟨hf,h⟩

theorem observe_mul {v : J → B → I → K} (x y : choice v) :
    observe v (x*y) = blend (observe v x) (observe v y) := by
  apply left_injective
  rw [left_mul,(recover x).2,(recover y).2,(recover _).2]
  rfl

end JetLength
