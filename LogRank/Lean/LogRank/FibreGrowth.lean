module

public import LogRank.FibreEnergy

/-! A product of two cubes inside a small set forces a bound on their dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}


theorem growth (h : 16^k ≤ 2^(a+k)*6^k) : k ≤ 3*a := by
  by_contra! hn
  have high : 2^a * 12^(3*a) ≤ 16^(3*a) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hh : 2^a * 12^k < 16^k := by
    clear h
    induction k, hn using Nat.le_induction with
    | base =>
      rw [pow_succ,mul_left_comm,pow_succ]
      exact (by nlinarith only [high,Nat.pow_pos (n := 3*a) (by decide : (0:ℕ)<16)])
    | succ k _ ih =>
      rw [pow_succ,← mul_assoc,pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_le ih (by decide) (by decide)
  rw [pow_add,mul_assoc,← mul_pow] at h
  exact hh.not_ge h

theorem two_cubes {v w : Fin k → B → ℝ} (hv : Independent v) (hw : Independent w)
    (C : Finset (B → ℝ)) (hs : C.card ≤ 2^(a+k))
    (cover : ∀ l r, point v l + point w r ∈ C) :
    k ≤ 3*a := by
  have ht := count_sums hv.energy hw.energy C
  have hf : ((cube v ×ˢ cube w).filter fun x => x.1 + x.2 ∈ C) = cube v ×ˢ cube w := by
    apply filter_true_of_mem
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨l,_,hl⟩ := mem_image.mp hx
    obtain ⟨r,_,hr⟩ := mem_image.mp hy
    rw [← hl,← hr]
    exact cover _ _
  rw [hf,card_product,hv.card,hw.card,← mul_pow,← pow_mul,mul_comm k,pow_mul] at ht
  apply growth
  exact ht.trans (Nat.mul_le_mul_right _ hs)

end LogRank.Fibre
