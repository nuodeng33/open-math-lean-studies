module

public import RankCompetition.NR01.ShadowPerimeterConflict

/-!
# Two adjacent centers extend to six points
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {e : Fin n}

theorem extend (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (h : F.Clean U i) (hb : F.Band (i-1-1)) (ha : F.dual.ready (i-1-1))
    (hc : i-1 ∈ F.block U) (hc' : i+1+1 ∈ F.block U) :
    i-1-1 ∈ F.block U := by
  by_contra hm
  obtain ⟨b,hs⟩ := start_here F.size hm (by simpa using hc) (by simpa using h.first)
  have hle := F.left_limit hn hsize h hs hb ha (by simpa using h.left)
  have hl := hs.len
  have h2 := (dist_step F.size (i-1-1)).2
  have h3 := Joint.dist_three hn (i-1-1)
  rw [sub_add_cancel,sub_add_cancel] at h2 h3
  rcases show (b-(i-1-1)).val = 2 ∨ (b-(i-1-1)).val = 3 by omega with he|he
  · have e : b = i := sub_left_inj.mp (Fin.ext (he.trans h2.symm))
    exact hs.after (e.symm ▸ h.second)
  have e : b = i+1 := sub_left_inj.mp (Fin.ext (he.trans h3.symm))
  exact hs.after (e.symm ▸ hc')

open Fin.CommRing

theorem six (hn : 35 ≤ n) {S : Finset (Fin n)}
    (h₀ : i-1-1 ∈ S) (h₁ : i-1 ∈ S) (h₂ : i ∈ S)
    (h₃ : i+1 ∈ S) (h₄ : i+1+1 ∈ S) (h₅ : i+1+1+1 ∈ S) : 6 ≤ S.card := by
  let f := fun k : Fin 6 => i-1-1 + (k.val : Fin n)
  have hin : Function.Injective f := by
    intro x y he
    have he' : (x.val : Fin n) = (y.val : Fin n) := add_left_cancel he
    apply Fin.ext
    rw [Fin.ext_iff,Fin.val_natCast,Fin.val_natCast,
      Nat.mod_eq_of_lt (show x.val < n by omega),Nat.mod_eq_of_lt (show y.val < n by omega)] at he'
    exact he'
  have hsub : univ.image f ⊆ S := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    fin_cases k
    · change i-1-1 + ((0:ℕ) : Fin n) ∈ S
      simpa using h₀
    · change i-1-1 + ((1:ℕ) : Fin n) ∈ S
      simpa using h₁
    · change i-1-1 + ((2:ℕ) : Fin n) ∈ S
      rw [Nat.cast_ofNat,show i-1-1+2=i by ring]
      exact h₂
    · change i-1-1 + ((3:ℕ) : Fin n) ∈ S
      rw [Nat.cast_ofNat,show i-1-1+3=i+1 by ring]
      exact h₃
    · change i-1-1 + ((4:ℕ) : Fin n) ∈ S
      rw [Nat.cast_ofNat,show i-1-1+4=i+1+1 by ring]
      exact h₄
    change i-1-1 + ((5:ℕ) : Fin n) ∈ S
    rw [Nat.cast_ofNat,show i-1-1+5=i+1+1+1 by ring]
    exact h₅
  have h := card_le_card hsub
  rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin] at h
  exact h

end Perimeter

end RankCompetition.NR01.Odd.Cubic
