import ObPerm

namespace FullRows
open Finset

variable {T X : Type} [Fintype T] [Zero X]

structure Bounds (read : X → T → ℤ) (pay : X → ℤ) (R : ℤ) : Prop where
  read_zero : ∀ t, read 0 t = 0
  free : pay 0 = 0
  positive : ∀ x, x≠0 → 1 ≤ pay x
  large : (Fintype.card T:ℤ) ≤ R+2
  identify : ∀ x, (∀ t, read x t = 0) → x=0
  gap : ∀ x y, x≠y → (∀ u v, read x u - read y u = read x v - read y v) →
    R ≤ pay x + pay y

theorem count_two {i j : T} (h : i ≠ j) {f : T → ℤ} {m : ℤ}
    (hm : ∀ l, m ≤ f l) (R : ℤ) (hij : R ≤ f i + f j) :
    R + ((Fintype.card T:ℤ)-2)*m ≤ ∑ l, f l := by
  classical
  have h1 : j ∈ (univ.erase i) := by simp [h.symm]
  let S := (univ.erase i).erase j
  have he : ((S.card:ℤ)+2) = Fintype.card T := by
    have h' := card_erase_add_one h1
    have h'' := card_erase_add_one (mem_univ i)
    unfold S
    rw [card_univ] at h''
    omega
  have hsum := sum_le_sum (s := S) (f := fun _ => m) (g := f) (fun l _ => hm l)
  rw [sum_const,nsmul_eq_mul] at hsum
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ h1,
    ← he,add_sub_cancel_right]
  unfold S at *
  omega

variable {read : X → T → ℤ} {pay : X → ℤ} {R : ℤ}
  (B : Bounds read pay R)
include B

theorem nonempty {z : T → X} (hz : clear (fun i t => read (z i) t))
    {i : T} (hi : z i ≠ 0) (k : T) (hk : z k = 0) :
    ∃ j, i≠j ∧ z j ≠ 0 := by
  by_contra h
  apply hi
  apply B.identify
  intro t
  have e := difference hz i k t i
  rw [hk,B.read_zero,B.read_zero] at e
  have a : ∑ l, read (z l) l = 0 := hz (Equiv.refl _)
  rw [sum_eq_single i] at a
  · omega
  · intro l _ hli
    have h0 : z l = 0 := Classical.byContradiction (fun ne => h ⟨l,hli.symm,ne⟩)
    rw [h0,B.read_zero]
  · simp

theorem lower {z : T → X} (hz : clear (fun i t => read (z i) t))
    {i j : T} (hij : z i ≠ z j) :
    R + Fintype.card T - 2 ≤ ∑ l, pay (z l) := by
  by_cases h : ∀ l, z l ≠ 0
  · have q := count_two (show i ≠ j from fun e => hij (e ▸ rfl))
      (f := fun l => pay (z l)) (fun l => B.positive _ (h l)) R
      (B.gap _ _ hij (difference hz i j))
    omega
  push Not at h
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,ha⟩ : ∃ a, z a ≠ 0 := by
    by_cases ht : z i = 0
    · exact ⟨j,fun e => hij (ht.trans e.symm)⟩
    · exact ⟨i,ht⟩
  have cost : ∀ l, z l ≠ 0 → R ≤ pay (z l) := by
    intro l hl
    have q := B.gap _ _ (show z l ≠ z k from hk.symm ▸ hl) (difference hz l k)
    rwa [hk,B.free,add_zero] at q
  obtain ⟨b,hb,hb'⟩ := nonempty B hz ha k hk
  have hp : ∀ l, 0 ≤ pay (z l) := by
    intro l
    by_cases e : z l = 0
    · rw [e,B.free]
    exact le_trans (by decide) (B.positive _ e)
  have u := count_two hb hp (R+R) (add_le_add (cost a ha) (cost b hb'))
  have := B.large
  omega

end FullRows
