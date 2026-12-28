module

public import LogRank.CornerGrid

/-! The payment implication only needs a single binary mixture
at each color and table. No global bound on the potential enters
this implication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

def Uniform : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), Fits f (2^(A * height (bitMatrix f).rank^p))

omit [Fintype X] [Fintype Y] in
theorem Fits.more (h : Fits f k) (he : k ≤ n) : Fits f n := by
  intro b
  obtain ⟨z,U,ht,hs⟩ := h b
  exact ⟨z,U,ht,fun y A ha hv => (hs.rows y A ha hv).trans he,
    fun x B hb hu => (hs.cols x B hb hu).trans he⟩

theorem cut_size {r : ℕ} (h : d+3+height r+6 ≤ n) :
    8*2^d*Grid.side (2*r) (2*n) < 2^(2*n) := by
  by_cases hz : Grid.side (2*r) (2*n) = 0
  · rw [hz,mul_zero]; exact Nat.two_pow_pos _
  have hh := Grid.length_price h
  rw [pow_succ,pow_add 2 d 3,Nat.mul_comm (2^d)] at hh
  apply (Nat.mul_lt_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans_le hh
  norm_num

theorem uniform_test (h : Uniform) : Grid.Test := by
  obtain ⟨A,p,hh⟩ := h
  let D (r : ℕ) := A * height r^p
  refine ⟨2*(A+3+7),p+1,fun r => ⟨2*(D r+3+height r+6),by omega,?_,?_⟩⟩
  · apply le_trans _ (Grid.menu_size (A+3) p r)
    have h₁ := Nat.one_le_pow p _ (height_pos r)
    unfold D
    rw [Nat.add_mul A 3]
    omega
  intro g hg
  have he : (bitMatrix g).rank ≤ r := hg
  have hu : A*height (bitMatrix g).rank^p ≤ D r :=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono he) _)
  exact ((hh _ _ g).more (Nat.pow_le_pow_right (by decide) hu)).square (cut_size le_rfl)

theorem Uniform.claim (h : Uniform) : Claim := (uniform_test h).claim

end LogRank.Corners
