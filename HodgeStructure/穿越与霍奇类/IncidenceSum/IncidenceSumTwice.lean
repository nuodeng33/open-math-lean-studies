import IncidenceSumGain

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem affine_step (hp : Price L B) {n : ℕ} {y z : M}
    (hy : (2 : ℕ)^n • y ∈ B (insert i s)) (hz : (2 : ℕ)^n • z ∈ B s) :
    (2 : ℕ)^(n+1) • (y + L i z) ∈ B (insert i s) := by
  have a := (B (insert i s)).nsmul_mem hy 2
  have b := hp i s _ hz
  rw [map_nsmul] at b
  rw [pow_succ', mul_smul, smul_add, smul_add]
  exact (B (insert i s)).add_mem a b

theorem twice (hp : Price L B) (c : I → Bool) (l : List I) (s : Finset I)
    (h : x ∈ hit L B c l s) : (2 : ℕ) ^ loss c l • x ∈ B (l.toFinset ∪ s) := by
  induction l generalizing s x with
  | nil => simpa [hit, loss] using h
  | cons i l ih =>
    rw [List.toFinset_cons, insert_union, loss]
    cases e : c i with
    | true =>
      rw [consume e] at h
      simpa using ih (insert i s) h
    | false =>
      obtain ⟨y,hy,z,hz,rfl⟩ := (screen e).mp h
      have a := ih (insert i s) hy
      rw [union_insert] at a
      simpa using affine_step hp a (ih s hz)

end IncidenceSum
