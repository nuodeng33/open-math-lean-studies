module

public import LogRank.ParallelSampling

/-! A common clique asks for a single set of positions in every
layer. Choosing the diagonal colors costs at most one bit per layer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

abbrev Layer (N : ℕ) := Fin N → Fin N → Bool

def Common (g : Fin t → Layer N) (s : ℕ) : Prop :=
  ∃ a : Fin s ↪ Fin N, ∀ i j k, g i (a j) (a k) = true

def Shared (R t n s : ℕ) : Prop :=
  ∀ g : Fin t → Layer (2^(t*n)), (∀ i, Function.swap (g i) = g i) →
    (∀ i j, g i j j = true) → (∀ i, (bitMatrix (g i)).rank ≤ (R+1)^2) → Common g s

theorem same_class {U C : Type} [Fintype U] [Fintype C] [Nonempty C] (p : U → C)
    (hs : Fintype.card C * s ≤ Fintype.card U) :
    ∃ (c : C) (a : Fin s ↪ U), ∀ j, p (a j) = c := by
  classical
  let S (c : C) := univ.filter fun u => p u = c
  have he : univ ⊆ univ.biUnion S := fun u hu =>
    mem_biUnion.mpr ⟨p u,mem_univ _,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c => (S c).card) univ_nonempty
  have hm := (card_le_card he).trans (card_biUnion_le_card_mul _ _ (S c).card hc)
  rw [card_univ,card_univ] at hm
  have ht := Nat.le_of_mul_le_mul_left (hs.trans hm) Fintype.card_pos
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card ↥(S c) by simpa using ht)
  exact ⟨c,a.trans ⟨Subtype.val,Subtype.val_injective⟩,fun j =>
    (mem_filter.mp (a j).property).2⟩

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem same_word (f : X → Y → Bool) (z : Fin t → Lists X Y (length t n)) :
    ∃ (b : Fin t → Bool) (l : Fin (2^(t*n)) ↪ Fin (length t n)),
      ∀ j i, f ((z i).1 (l j)) ((z i).2 (l j)) = b i := by
  obtain ⟨b,l,h⟩ := same_class (s := 2^(t*n))
    (fun j : Fin (length t n) => fun i => f ((z i).1 j) ((z i).2 j)) (by
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,
        length,Nat.mul_succ,pow_add,Nat.mul_comm])
  exact ⟨b,l,fun j => congrFun (h j)⟩

omit [Nonempty X] [Nonempty Y] in
theorem Shared.forces (e : Shared R t n s) (hf : (bitMatrix f).rank ≤ R)
    (z : Fin t → Lists X Y (length t n)) :
    ∃ a : Fin s ↪ Fin (length t n), ∀ i : Fin t, ∃ b : Bool,
      ∀ j k, f ((z i).1 (a j)) ((z i).2 (a k)) = b := by
  obtain ⟨b,l,hl⟩ := same_word f z
  let u (i : Fin t) (x : X) (y : Y) := decide (f x y = b i)
  let p (i : Fin t) (j : Fin (2^(t*n))) := ((z i).1 (l j),(z i).2 (l j))
  let g (i : Fin t) (j k : Fin (2^(t*n))) := Dilute.mirror (u i) (p i j) (p i k)
  have hu i j k : g i j k = (u i ((z i).1 (l j)) ((z i).2 (l k)) &&
      u i ((z i).1 (l k)) ((z i).2 (l j))) := rfl
  have hs i : Function.swap (g i) = g i := by
    funext j k
    rw [Function.swap,hu,hu,Bool.and_comm]
  have hd i j : g i j j = true := by simp [hu,u,hl]
  have hr i : (bitMatrix (g i)).rank ≤ (R+1)^2 := by
    apply (rank_pullInputs (Dilute.mirror (u i)) (p i) (p i)).trans
    rw [Dilute.rank_mirror]
    apply Nat.pow_le_pow_left
    have he : bitMatrix (u i) = colorMatrix f (b i) := by ext; simp [u]
    rw [he]
    exact (color_rank_le f _).trans (Nat.add_le_add_right hf 1)
  obtain ⟨a,ha⟩ := e g hs hd hr
  refine ⟨a.trans l,fun i => ⟨b i,fun j k => ?_⟩⟩
  have hx := ha i j k
  rw [hu,Bool.and_eq_true] at hx
  exact of_decide_eq_true hx.1

end LogRank.Grid
