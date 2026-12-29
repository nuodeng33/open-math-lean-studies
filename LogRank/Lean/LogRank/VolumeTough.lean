module

public import LogRank.VolumePermute

/-! One actual obstruction controls all sufficiently dense submatrices, including further choices within them. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable {L : ℝ} {g : X → Y → Bool}

def Tough [Fintype X] [Fintype Y] (g : X → Y → Bool) (q : ℕ) (L : ℝ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y),
    Fintype.card X ≤ 2^q*Fintype.card I → Fintype.card Y ≤ 2^q*Fintype.card J →
    areaRoot I J*L < nuclear (Paths.signed (fun i j => g (l i) (e j)))

def cost (r q : ℕ) (L : ℝ) :=
  height r*(q+1+⌊charge r L⌋₊+1+height r)+3

variable [Fintype X] [Fintype Y]

theorem Tough.swap (h : Tough g q L) : Tough (Function.swap g) q L := by
  intro I J _ _ l e hl he
  have ha := h e l he hl
  rw [← trans] at ha
  rw [show areaRoot J I = areaRoot I J by unfold areaRoot;rw [mul_comm]] at ha
  exact ha

theorem Tough.restrict {s h' : ℕ} (h : Tough g q L)
    [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y)
    (hl : Fintype.card X ≤ 2^h'*Fintype.card I) (he : Fintype.card Y ≤ 2^h'*Fintype.card J)
    (hs : h'+s ≤ q) : Tough (fun i j => g (l i) (e j)) s L := by
  intro U V _ _ x y hx hy
  have hx' : 2^h'*2^s ≤ 2^q := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hs
  exact h (x.trans l) (y.trans e)
    (hl.trans ((Nat.mul_le_mul_left _ hx).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hx')))
    (he.trans ((Nat.mul_le_mul_left _ hy).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hx')))

end LogRank.Volume
