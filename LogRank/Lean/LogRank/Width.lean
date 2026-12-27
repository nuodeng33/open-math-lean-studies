module

public import LogRank.Messages
public import PolygonXC.Basic

/-! Finite protocols yield nonnegative factorizations of both color matrices. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open LogRankConjecture PolygonXC

variable {X Y : Type} {f : X → Y → Bool} {n d : ℕ}

def colorMatrix (f : X → Y → Bool) (b : Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y = b then 1 else 0

@[simp] theorem colorMatrix_apply (f : X → Y → Bool) (b : Bool) (x : X) (y : Y) :
    colorMatrix f b x y = if f x y = b then 1 else 0 := rfl

theorem colorMatrix_true (f : X → Y → Bool) : colorMatrix f true = bitMatrix f := rfl

theorem width_witness {M : X → Y → ℝ} (hw : Width M n) :
    ∃ (U : X → Fin n → ℝ) (V : Y → Fin n → ℝ),
      (∀ x i, 0 ≤ U x i) ∧ (∀ y i, 0 ≤ V y i) ∧
      ∀ x y, M x y = ∑ i, U x i * V y i := by
  obtain ⟨U, hu, hv⟩ := hw
  choose V hv he using hv
  exact ⟨U, V, hu, hv, fun x y => he y x⟩

theorem width_rank [Finite Y] {M : Matrix X Y ℝ} (hw : Width M n) : M.rank ≤ n := by
  obtain ⟨U, V, _, _, he⟩ := width_witness hw
  let A : Matrix X (Fin n) ℝ := Matrix.of U
  let B : Matrix (Fin n) Y ℝ := Matrix.of fun i y => V y i
  have h : M = A * B := Matrix.ext fun x y => he x y
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

theorem width_covers {b : Bool} (hw : Width (colorMatrix f b) n) : Covers f b n := by
  obtain ⟨U, V, hu, hv, he⟩ := width_witness hw
  refine ⟨fun i => {x | 0 < U x i}, fun i => {y | 0 < V y i}, fun x y => ?_⟩
  change f x y = b ↔ ∃ i, 0 < U x i ∧ 0 < V y i
  have hs := he x y
  simp only [colorMatrix_apply] at hs
  constructor
  · intro h
    rw [ite_eq_left h] at hs
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i, U x i * V y i ≠ 0 from hs ▸ one_ne_zero)
    exact ⟨i, lt_of_le_of_ne (hu x i) (fun e => hi (by rw [← e, zero_mul])),
      lt_of_le_of_ne (hv y i) (fun e => hi (by rw [← e, mul_zero]))⟩
  · rintro ⟨i, hxi, hyi⟩
    by_contra h
    rw [ite_eq_right h] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun j _ => mul_nonneg (hu x j) (hv y j))).mp hs.symm i (Finset.mem_univ _)
    exact (mul_pos hxi hyi).ne this.symm

private theorem width_join (M : Bool → X → Y → ℝ) (hw : ∀ b, Width (M b) n)
    (u : X → Bool → ℝ) (v : Y → Bool → ℝ)
    (hu : ∀ x b, 0 ≤ u x b) (hv : ∀ y b, 0 ≤ v y b)
    (T : X → Y → ℝ) (he : ∀ x y, T x y = ∑ b, (u x b * v y b) * M b x y) :
    Width T (n * 2) := by
  choose U V hU hV E using fun b => width_witness (hw b)
  let e : Fin (n * 2) ≃ Bool × Fin n :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  refine ⟨fun x i => u x (e i).1 * U (e i).1 x (e i).2,
    fun x i => mul_nonneg (hu _ _) (hU _ _ _), fun y =>
    ⟨fun i => v y (e i).1 * V (e i).1 y (e i).2,
     fun i => mul_nonneg (hv _ _) (hV _ _ _), fun x => ?_⟩⟩
  rw [he]
  symm
  refine (Fintype.sum_equiv e _
    (fun bi => u x bi.1 * U bi.1 x bi.2 * (v y bi.1 * V bi.1 y bi.2))
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

theorem protocol_width (P : Protocol X Y) (b : Bool) (hd : P.depth ≤ d) :
    Width (colorMatrix P.eval b) (2 ^ d) := by
  induction P generalizing d with
  | leaf a =>
    let o : Fin (2 ^ d) := ⟨0, Nat.two_pow_pos d⟩
    refine ⟨fun _ i => if i = o then 1 else 0, fun _ i => by by_cases hi : i = o <;> simp [hi],
      fun _ => ⟨fun _ => if a = b then 1 else 0, fun _ => by by_cases ha : a = b <;> simp [ha], fun _ => ?_⟩⟩
    simp [Protocol.eval]
  | sendLeft p next ih =>
    cases d with
    | zero => simp [Protocol.depth] at hd
    | succ d =>
      simp only [Protocol.depth] at hd
      have hw (a : Bool) : Width (colorMatrix (next a).eval b) (2 ^ d) :=
        ih a (by cases a <;> omega)
      rw [pow_succ]
      refine width_join _ hw (fun x a => if p x = a then 1 else 0) (fun _ _ => 1)
        (by intros; split <;> simp) (by intros; simp) _ fun x y => ?_
      cases h : p x <;> simp [Protocol.eval, h]
  | sendRight p next ih =>
    cases d with
    | zero => simp [Protocol.depth] at hd
    | succ d =>
      simp only [Protocol.depth] at hd
      have hw (a : Bool) : Width (colorMatrix (next a).eval b) (2 ^ d) :=
        ih a (by cases a <;> omega)
      rw [pow_succ]
      refine width_join _ hw (fun _ _ => 1) (fun y a => if p y = a then 1 else 0)
        (by intros; simp) (by intros; split <;> simp) _ fun x y => ?_
      cases h : p y <;> simp [Protocol.eval, h]

theorem Computes.width (h : Computes f d) (b : Bool) :
    Width (colorMatrix f b) (2 ^ d) := by
  obtain ⟨P, rfl, hd⟩ := h
  exact protocol_width P b hd

theorem Computes.covers (h : Computes f d) (b : Bool) :
    Covers f b (2 ^ d) := width_covers (h.width b)

theorem Computes.rank_le [Finite Y] (h : Computes f d) :
    (bitMatrix f).rank ≤ 2 ^ d := width_rank (M := bitMatrix f) (h.width true)

end LogRank
