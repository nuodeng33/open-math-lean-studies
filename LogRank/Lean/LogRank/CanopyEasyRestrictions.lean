module

public import LogRank.CanopyEasyMargin

/-! Hereditary margin estimates only need injective restrictions of the given inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

open SignTest
variable {I J : Type} {R : ℕ}

omit [Fintype X] [Fintype Y] in
def Every (f : X → Y → Bool) (b a : ℕ) :=
  ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (p : J ↪ Y), Piece (fun i j => f (l i) (p j)) b a

omit [Fintype X] [Fintype Y] in
theorem Every.pull (h : Every f b a) (l : I ↪ X) (p : J ↪ Y) :
    Every (fun i j => f (l i) (p j)) b a :=
  fun _ _ _ _ _ _ u v => h _ _ (u.trans l) (v.trans p)

omit [Fintype X] [Fintype Y] in
theorem Every.swap (h : Every f b a) : Every (Function.swap f) b a := by
  intro I J _ _ _ _ l p
  obtain ⟨A,D,hc,hs⟩ := h _ _ p l
  exact ⟨D,A,by rwa [Nat.mul_comm (Fintype.card I),Nat.mul_comm D.card],hs.swap⟩

theorem Every.direction (h : Every f b a)
    (hb : 0 < b) (hr : 4 ≤ R) (hf : (bitMatrix f).rank ≤ R) :
    Direction f ((R+1)/2) (2^charge a b R) := by
  apply SignTest.direction hr hf hb
  intro A D ha hd
  let _ := ha.to_subtype
  let _ := hd.to_subtype
  exact h ↥A ↥D (Function.Embedding.subtype _) (Function.Embedding.subtype _)

variable {B : ℕ}

def RestrictedCost (B a R c : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Every f B a → (bitMatrix f).rank ≤ R → Computes f c

theorem restricted_step {c : ℕ} (hb : 0 < B) (hr : 4 ≤ R)
    (next : RestrictedCost B a ((R+1)/2) c) : RestrictedCost B a R (allowance a B R + c) := by
  intro X Y _ _ f h hf
  obtain ⟨n,m,hn,hm,l,r,_,_,_,ht,_,hw,_⟩ := finite_reduction f
  let g := fun i j => f (l i) (r j)
  have hg : Every g B a := h.pull l r
  have hs := hg.direction hb hr (ht.trans_le hf)
  have hc : 2^charge a B R * (R+1) ≤ 2^allowance a B R := by
    unfold allowance
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height R)
  have hl : 2^(bitMatrix f).rank < 2^(R+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  apply (hw _).mp
  rcases hs with hx|hy
  · exact hx.compute (Nat.two_pow_pos _) (by rw [Fintype.card_fin]; exact hn.trans_lt hl)
      hc g (fun _ hs => next _ _ _ (hg.pull (Function.Embedding.subtype _) (Function.Embedding.refl _)) hs)
  exact (hy.compute (Nat.two_pow_pos _) (by rw [Fintype.card_fin]; exact hm.trans_lt hl)
    hc (Function.swap g) (fun _ hs => next _ _ _ (hg.swap.pull (Function.Embedding.subtype _) (Function.Embedding.refl _)) hs)).swap

theorem restricted_levels (hb : 0 < B) (a n : ℕ) :
    RestrictedCost B a (2^n+1) (n*perStep B a n+4) := by
  induction n with
  | zero =>
    intro X Y _ _ f _ hf
    exact (computes_rank_succ f).weaken (by omega)
  | succ n ih =>
    intro X Y _ _ f h hf
    by_cases hr : 4 ≤ 2^(n+1)+1
    case neg => exact (computes_rank_succ f).weaken (by omega)
    have he : (2^(n+1)+1+1)/2=2^n+1 := by rw [pow_succ]; omega
    have hm : perStep B a n ≤ perStep B a (n+1) := by
      unfold perStep
      rw [add_assoc n 1 3,show 1+3=3+1 by decide,← add_assoc n 3 1,Nat.mul_succ (128*B) (n+3)]
      omega
    have hx := Nat.mul_le_mul_left n hm
    have ht := allowance_le B a (n+1)
    exact (restricted_step (a := a) (c := n*perStep B a n+4) hb hr (by rw [he]; exact ih) _ _ f h hf).weaken (by
      rw [Nat.succ_mul n]
      omega)

end LogRank.CanopyEasy
