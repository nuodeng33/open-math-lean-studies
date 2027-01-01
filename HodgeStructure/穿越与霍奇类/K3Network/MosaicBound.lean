import MosaicNormalize

namespace KSMosaic
open Finset
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {n r d : ℕ}

inductive Entry (K V : Type) [Field K] [AddCommGroup V] [Module K V] : ℕ → Type
  | graph (r d n : ℕ) (U : Roots K r d) (hr : 0 < r) (e : Fin d) (v : V) :
        Entry K V n
  | product (r d n : ℕ) (U : Roots K r d) (v : V) : Entry K V (r*n)
  | src (a b f : ℕ) (v : V) : Entry K V (a*f)
  | dst (a b f : ℕ) (v : V) : Entry K V (b*f)

def part {n : ℕ} : Entry K V n → Block K V n
  | .graph _ _ _ U hr e v => leftAtom U hr e v
  | .product _ _ _ U v => rightOrbit U v
  | .src a b f v => leftColours a b f v
  | .dst a b f v => rightColours a b f v

theorem add_table {I : Type} [Fintype I] (F : I → Block K V n)
    {z : V} (h : ∑ i, (F i).total = (n:K) • z) (a b : Fin n) :
    (∑ i, (F i).action a b) = if a = b then z else 0 := by
  have nz : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt a.isLt).ne'
  have inj : Function.Injective (fun w : V => (n:K) • w) := by
    intro u w e
    change (n:K) • u = (n:K) • w at e
    have r := congrArg (fun z : V => (n:K)⁻¹ • z) e
    simpa only [smul_smul, inv_mul_cancel₀ nz, one_smul] using r
  apply inj
  change (n:K) • _ = (n:K) • _
  rw [smul_sum]
  simp_rw [Block.sound]
  by_cases he : a = b <;> simp [he, h]

theorem equation {I : Type} [Fintype I] (F : I → Entry K V n)
    {z : V} (h : ∑ i, (part (F i)).total = (n:K) • z) (a b : Fin n) :
    (∑ i, (part (F i)).action a b) = if a = b then z else 0 :=
  add_table (fun i => part (F i)) h a b

end KSMosaic
