import SwCut

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a x y z : Module.End K V} {i j m n : ℕ}
variable {D : Submodule K (Module.End K V)}
variable {F G : Module.End K (Module.End K V)}

def cut (a : Module.End K V) (i : ℕ) : Module.End K (Module.End K V) :=
  ((↑(2:ℕ) : K) - (i:K))⁻¹ • (ad a - (i:K) • 1)

theorem cut_apply (a x : Module.End K V) (i : ℕ) :
    cut a i x = ((↑(2:ℕ) : K) - (i:K))⁻¹ • (ad a x - (i:K) • x) := rfl

theorem pure_kill (h : Pure a i x) : cut a i x = 0 := by
  rw [cut_apply,h,sub_self,smul_zero]

theorem cut_filters [CharZero K] (l : ∀ z ∈ D, ad a z ∈ D) (s : 3 ≤ i) :
    Filtered a D (cut a i) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have w : ((↑(2:ℕ) : K) - (i:K)) ≠ 0 :=
      sub_ne_zero.mpr (fun h => (show (2:ℕ) ≠ i by omega) (Nat.cast_injective h))
    rw [cut_apply,hz,← sub_smul,inv_smul_smul₀ w]
  · intro z hz
    rw [cut_apply]
    exact D.smul_mem _ (D.sub_mem (l z hz) (D.smul_mem _ hz))
  · intro T h
    rw [cut,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,h,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one]

end ScaleWords
