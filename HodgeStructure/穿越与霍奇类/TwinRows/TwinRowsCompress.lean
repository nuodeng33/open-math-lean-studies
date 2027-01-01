import TwinRowsCapacity

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

theorem value (a : I → Bool) (b : Bool) (i : I) :
    x (chosen x v s a b i) = s.coeff (i,flip a b i) • v i := s.val _

include hv in
theorem independent (a : I → Bool) (b : Bool) :
    LinearIndependent K (x ∘ chosen x v s a b) := by
  let w : I → Kˣ := fun i => Units.mk0 _ (s.nz (i,flip a b i))
  have he : x ∘ chosen x v s a b = fun i => (w i : K) • v i :=
    funext (value x v s a b)
  rw [he]
  exact hv.units_smul w

theorem spaces (a : I → Bool) (b : Bool) :
    Submodule.span K (Set.range (x ∘ chosen x v s a b)) =
    Submodule.span K (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [comp_apply,value x v s a b i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (Submodule.smul_mem_iff _ (s.nz (i,flip a b i))).mp
    rw [← value x v s a b i]
    exact Submodule.subset_span ⟨i,rfl⟩

end TwinRows
