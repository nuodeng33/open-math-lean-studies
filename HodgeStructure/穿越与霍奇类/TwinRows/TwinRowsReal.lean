import TwinRowsPair

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

variable [Fintype P] [Fintype J] (blk : P → J) (z : I → P)
    (ha : valid f a) (h : flat f a)
    (hc : cancels blk f) (hi : LinearIndependent ℝ (f ∘ z))
include ha h hc hi

theorem copy_rows : ∃ s : Sample (K := ℝ) (f ∘ z) f, ∀ i, s.pos (i,false) = z i := by
  have hw (i : I) := collide f a ha h (net_zero f blk hc) (p := z i) (hi.ne_zero i)
  choose t ht w hw' hv using hw
  let k (p : I × Bool) := if p.2 then t p.1 else z p.1
  let c (p : I × Bool) := if p.2 then w p.1 else (1:ℝ)
  refine ⟨⟨k,c,?_,?_,?_⟩,fun _ => rfl⟩
  · rintro ⟨i,_|_⟩ <;> simp [c,hw']
  · rintro ⟨i,_|_⟩ <;> simp [c,k,hv]
  · exact ht

end TwinRows
