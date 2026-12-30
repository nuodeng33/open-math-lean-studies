module

public import LogRank.BracketTrace

/-! A finite family contains every label produced by at most n
reductions. Its definition is independent of the sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y]

def pool (W : Submodule ℝ (Y → ℝ)) : ℕ → Finset (Label Y)
  | 0 => {stamp 0}
  | n+1 => image₂ join (traces W univ ×ˢ traces W univ) (pool W n)

theorem stamp_mem (hv : v ∈ W) : stamp v ∈ traces W univ ×ˢ traces W univ := by
  apply mem_product.mpr
  exact ⟨by simpa [stamp] using trace_mem hv univ,
    by simpa [stamp] using trace_mem (W.neg_mem hv) univ⟩

theorem grow (hv : v ∈ W) {A : Label Y} (hA : A ∈ pool W n) :
    join (stamp v) A ∈ pool W (n+1) := by
  rw [pool]
  exact mem_image₂.mpr ⟨_,stamp_mem hv,_,hA,rfl⟩

theorem blank (W : Submodule ℝ (Y → ℝ)) (n : ℕ) : stamp 0 ∈ pool W n := by
  induction n with
  | zero => simp [pool]
  | succ n ih => simpa [join,stamp] using grow W.zero_mem ih

theorem pool_count (hw : finrank ℝ W ≤ k) (n : ℕ) :
    (pool W n).card ≤ (Fintype.card Y+1)^(k*2*n) := by
  induction n with
  | zero => simp [pool]
  | succ n ih =>
    rw [pool,mul_add,mul_one,pow_add,mul_comm (_^(k*2*n)),show k*2 = k+k by omega,pow_add _ k k]
    apply (card_image₂_le ..).trans
    rw [card_product]
    have h := trace_bound hw (univ : Finset Y)
    rw [card_univ] at h
    exact Nat.mul_le_mul (Nat.mul_le_mul h h) (by simpa only [mul_two] using ih)

end LogRank.Bracket
