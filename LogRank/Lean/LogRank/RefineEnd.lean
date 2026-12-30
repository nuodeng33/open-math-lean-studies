module

public import LogRank.RefineBase

/-! The rank of the terminal feature matrix and the number of retained columns
use different powers of the same parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
open StatePick
variable {X Y Z : Type} {B d j r : ℕ}
set_option exponentiation.threshold 72000

private theorem end_width {n : ℕ} (hb : 32 ≤ B) (hw : n ≤ 2^(B^200)) :
    (n+1)^(160*B^53768) ≤ 2^(B^54000) := by
  have h₀ : 1 ≤ B := by omega
  have h₁ : n+1 ≤ 2^(B^200+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow (B^200) 2 (by decide)
    omega
  apply (Nat.pow_le_pow_left h₁ _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hu : B^200+1 ≤ 2*B^200 := by have := Nat.one_le_pow 200 B h₀; omega
  calc
    _ ≤ (2*B^200)*(160*B^53768) := Nat.mul_le_mul_right _ hu
    _ = 320*B^(200+53768) := by rw [pow_add,mul_mul_mul_comm]; rfl
    _ ≤ B^2*B^(200+53768) :=
      Nat.mul_le_mul_right _ ((by decide : 320 ≤ 32^2).trans (Nat.pow_le_pow_left hb 2))
    _ ≤ B^54000 := by rw [← pow_add]; exact Nat.pow_le_pow_right h₀ (by decide)

private theorem end_cost (hb : 32 ≤ B) :
    128*(1+(B^17493+2))*2*(B^54000+1) ≤ B^71800 := by
  have h₀ : 1 ≤ B := by omega
  have h₁ : 32 ≤ B^17493 := hb.trans (Nat.le_self_pow (by decide) _)
  have h₂ := Nat.one_le_pow 54000 B h₀
  calc
    _ ≤ 128*(2*B^17493)*2*(2*B^54000) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
    _ = 1024*B^(17493+54000) := by
      rw [pow_add,← mul_assoc 128,mul_right_comm (128*2),mul_mul_mul_comm]
      rfl
    _ ≤ B^2*B^(17493+54000) :=
      Nat.mul_le_mul_right _ ((by decide : 1024 ≤ 32^2).trans (Nat.pow_le_pow_left hb 2))
    _ ≤ B^71800 := by rw [← pow_add]; exact Nat.pow_le_pow_right h₀ (by decide)

variable [Fintype X] [Fintype Y] [Fintype Z]
  {f : X → Y → Bool} {w : X → Z → ℝ} {P : X → Finset Y}

omit [Fintype Y] in
private theorem end_masks (hb : 32 ≤ B) (hd : d ≤ B)
    (hw : Fintype.card Z ≤ 2^(B^200))
    (he : ∀ x, en (w x) ≤ (B:ℝ)^53000)
    (hf : ∀ x, ∀ y ∈ P x, Represents f w (B^32) 10 d x y) :
    ∃ z : Matrix X X ℝ, (∀ i, z i ⬝ᵥ z i ≤ 1) ∧
      z.rank ≤ 2^(B^54000) ∧ Tests f z P 2 := by
  have hs : B ≤ B^32 := Nat.le_self_pow (by decide) _
  have hu : 2 ≤ B^32 := le_trans (by omega : 2 ≤ B) hs
  let e := Fintype.equivFin Z
  let v := relabel e ((↑(B^32):ℝ) • w)
  refine StatePick.masks (w := v) (u := (B^32)^22) (d := 160*B^53768)
    (by positivity) (by positivity) ?_ ?_
    (fun x y hy => Tuned.mask_bound (hf x y hy) e hu (hd.trans hs))
  · intro x
    unfold v
    rw [← en,relabel_en,Pi.smul_apply,Square.en_factor]
    push_cast
    rw [← mul_assoc (160 * _) (((B:ℝ)^32)^2)]
    apply (mul_le_mul_of_nonneg_left (he x) (by positivity)).trans
    rw [mul_assoc,mul_assoc,← pow_mul,← pow_mul,← pow_add,← pow_add]
  rw [Fintype.card_fin]
  exact end_width hb hw

theorem terminal {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype Z]
    {f : X → Y → Bool} {w : X → Z → ℝ} {P : X → Finset Y} {B d j r : ℕ}
    (hb : 32 ≤ B) (hd : d ≤ B) (hj : j ≤ B) (hr : r+1 ≤ 2^(B^3))
    (ht : Counts (B^17) j (fun _ => univ) P)
    (hw : Fintype.card Z ≤ 2^(B^200))
    (he : ∀ x, en (w x) ≤ (B:ℝ)^53000)
    (hf : ∀ x, ∀ y ∈ P x, Represents f w (B^32) 10 d x y) :
    ∃ (T : Finset X) (c : Bool), Fintype.card X ≤ 2^(B^71800)*T.card ∧
      Fintype.card Y ≤ 2^(B^17493+3)*(Abundant.bad (Function.swap f) T (2*(r+1)) c).card := by
  obtain ⟨z,hz,hzrank,hztest⟩ := end_masks hb hd hw he hf
  have hs : B ≤ B^17 := Nat.le_self_pow (by decide) _
  have hh (i : X) : Fintype.card Y ≤ 2^(B^17493)*(P i).card := by
    have h := StatePick.every_row (le_trans (by omega : 2 ≤ B) hs) (hj.trans hs) ht i
    rw [← pow_mul B 17 1029] at h
    exact h
  have ha : 2*(r+1) ≤ 2^(B^17493+2) := by
    apply (Nat.mul_le_mul_left 2 hr).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide)
      (by have := Nat.pow_le_pow_right (by omega : 1 ≤ B) (by decide : 3 ≤ 17493); omega)
  have hl := (view z univ).lower (avg_bounded hz _) ((avg_rank z _).trans hzrank)
  have hl' : -(view z univ).val ≤ ((B^54000:ℕ):ℝ)+1 := by linarith only [hl]
  obtain ⟨T,_,hn,hsize,hu⟩ := choose_set hz univ_nonempty (by decide : 0 < 2) hl' (B^17493+2)
  rw [card_univ] at hsize
  have hx := hsize.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (end_cost hb)))
  by_contra! h
  apply conflict hn hu hztest (fun i _ => hh i) _ le_rfl ha
  intro c
  have h' := h T c hx
  rw [pow_add,mul_comm (2^(B^17493))] at h'
  exact h'.le

end LogRank.Refine
