import TwinRowsCompress

namespace TwinRows

open Function Finset
open scoped Classical

variable {I J P H K : Type*} [Field K] [AddCommGroup H] [Module K H]
    (blk : P → J) (x : P → H) (v : I → H)
variable (s : Sample (K := K) v x) (hv : LinearIndependent K v)

variable [Fintype I] [Fintype P]

variable [Fintype J]

def success (y : Bool → I → P) (K : Type*) [Field K] [Module K H] : Prop :=
  Function.Injective (fun u : Bool × I => y u.1 u.2) ∧
  (∀ b j, (fibre (blk ∘ y b) j).card ≤ (fibre blk j).card / 2) ∧
  (∀ b, LinearIndependent K (x ∘ y b)) ∧
  (∀ b, Submodule.span K (Set.range (x ∘ y b)) = Submodule.span K (Set.range v))

include hv s in
theorem disjoint_choices (hc : cancels blk x) :
    ∃ y : Bool → I → P, success blk x v y K := by
  obtain ⟨a,ha⟩ := two_lists blk x v s hv hc
  exact ⟨chosen x v s a,separate x v s hv a,ha,independent x v s hv a,spaces x v s a⟩

omit [Fintype I] [Fintype P] in
theorem paired_row (i : I) (a : I → Bool) :
    ∃ b b' : Bool, b ≠ b' ∧
       chosen x v s a b i = s.pos (i,true) ∧ chosen x v s a b' i = s.pos (i,false) := by
  cases ha : a i
  · exact ⟨true,false,by decide,by simp [chosen,flip,ha],by simp [chosen,flip,ha]⟩
  · exact ⟨false,true,by decide,by simp [chosen,flip,ha],by simp [chosen,flip,ha]⟩

end TwinRows
