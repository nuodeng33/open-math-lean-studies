module

public import LogRank.BlockFourthLocal

/-! A short protocol always supplies a further rectangle satisfying the fourth-moment test in dimension one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}


variable {f : X → Y → Bool}

theorem constant [Fintype Y] [Nonempty Y] {w : Bool} (hf : ∀ i j, f i j = w)
    (hk : 0 < k) (h : ℕ) : Witness f h k := by
  let a (_ : X) (_ : Unit) : ℝ := if w then -1 else 1
  let B (_ : Y) (_ : Unit) : ℝ := 1
  refine ⟨Unit,Unit,inferInstance,inferInstance,a,B,fun _ => 1,⟨?_,?_,?_⟩,?_,?_⟩
  · simp
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro i j
    simp [a,B,dotProduct,Paths.signed,hf]
  · intro v z
    simp [B,dotProduct]
  · intro M hm
    have he := hm ()
    have h₀ : M = 0 := by
      ext i j
      cases i
      cases j
      simpa [dot] using he
    simp [h₀,test,mass]
  simpa using (show 1 ≤ k by omega)

theorem local_of_short (hf : Computes f m) (hb : m < b) (hk : 0 < k) (r : ℕ) :
    Local f r k b := by
  intro A B _ hB
  obtain ⟨U,hu,V,hv,h₁,h₂,w,hw⟩ :=
    large_block_of_covers (by positivity : 0 < 2^m)
      (hf.covers false) (hf.covers true) A B
  have he : 2^m+2^m ≤ 2^b := by
    rw [← Nat.mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hb
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hB.card_pos.trans_le h₂))).to_subtype
  exact ⟨U,hu,V,hv,h₁.trans (Nat.mul_le_mul_right _ he),
    h₂.trans (Nat.mul_le_mul_right _ he),
    Or.inl (constant (w := w) (fun i j => hw _ i.property _ j.property) hk _)⟩

end LogRank.BlockFourth
