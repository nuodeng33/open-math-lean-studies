module

public import LogRank.ErasureIff

/-! A strict half-unit error may be tested after changing individual answers. A rank-proportional edit penalty suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable {S : Finset X} {T : Finset Y}

def Fit (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (s h : ℕ) :=
  ∃ A ⊆ S, ∃ B ⊆ T, S.card ≤ 2^h*A.card ∧ T.card ≤ 2^h*B.card ∧
    ∃ g : ↥A → ↥B → Bool, s*changes (block f A B) g ≤ h*(A.card*B.card) ∧
      freeMenuError (Function.swap g) h (2^h) < 1/2

theorem Fit.offer (hg : Fit f S T s h) (hh : 1 ≤ h) :
    Offer f S T s (7*h*height s) := by
  obtain ⟨U,hu,V,hv,hx,hy,g,he,ht⟩ := hg
  rw [changes_eq] at he
  have hz : h ≤ h*height s := Nat.le_mul_of_pos_right _ (height_pos _)
  refine ⟨U,hu,V,hv,h,h,h,h+height s*h,hx,hy,?_,?_,_,he,?_⟩
  · rw [mul_assoc]
    omega
  · rw [mul_assoc,mul_comm (height s)]
    omega
  apply Menu.few
  exact readout (f := block f U V) (fun x y => hit_eq x y) (Nat.two_pow_pos _) le_rfl ht

theorem fit_of_covers (h₀ : Covers f false (2^t)) (h₁ : Covers f true (2^t))
    (hc : t+1 ≤ h) (s : ℕ) (S : Finset X) (T : Finset Y) :
    Fit f S T s h := by
  obtain ⟨A,ha,B,hb,hx,hy,b,he⟩ := large_block_of_covers (Nat.two_pow_pos _) h₀ h₁ S T
  rw [← mul_two,← pow_succ] at hx hy
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hc
  refine ⟨A,ha,B,hb,hx.trans (Nat.mul_le_mul_right _ hm),hy.trans (Nat.mul_le_mul_right _ hm),
    block f A B,by simp [changes],?_⟩
  let g := Function.swap (block f A B)
  have ht : Thin g h univ := by
    have hu : (bitMatrix (strip g univ)).rank ≤ b.toNat :=
      bit_block_rank (f := g) (b := b) (Subtype.val : ↥(univ : Finset ↥B) → ↥B) id
        (fun i j => he _ j.property _ i.val.property)
    exact hu.trans (by cases b <;> simp; omega)
  have hj : 0 < 2^h := Nat.two_pow_pos _
  have hw : Library (Thin g h) univ (2^h) :=
    ⟨{univ},by simpa using (show 1 ≤ 2^h from hj),by simpa using ht,
      fun x hx => ⟨univ,mem_singleton_self _,hx⟩⟩
  exact ((freeMenu_zero_iff g h hj).mpr hw).trans_lt (by norm_num)

end LogRank.Erasure
