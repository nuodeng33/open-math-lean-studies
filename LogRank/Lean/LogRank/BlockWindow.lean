module

public import LogRank.BlockBoard

/-! The active block is read in full. The queries outside it are short prefixes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


abbrev Site (n : ℕ) := Fin n × Fin n

def window (B : Board n) (u : Key n) : Finset (Site n) :=
  if n ≤ 64*u.2.card then
    (univ.image fun b => (u.1,b)) ∪
      univ.biUnion (fun a => (B.segment u.1 (B.time u.2 a)).image fun b => (a,b))
  else ∅

theorem window_card (B : Board n) (u : Key n) : (window B u).card ≤ 1025*n := by
  unfold window
  split
  · rename_i h
    have hs := (B.hit _ h).1
    have ha : (univ.image fun b : Fin n => (u.1,b)).card ≤ n :=
      card_image_le.trans (by simp)
    have ht (a : Fin n) :
        ((B.segment u.1 (B.time u.2 a)).image fun b => (a,b)).card ≤
          512 * (B.time u.2 a + 1) := card_image_le.trans (B.width _ _)
    refine (card_union_le _ _).trans
      ((Nat.add_le_add ha (card_biUnion_le.trans (sum_le_sum fun a _ => ht a))).trans ?_)
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  simp

def readBits (B : Board n) (u : Key n) (x : Square n) (p : ↥(window B u)) : Letter :=
  x p.val.1 p.val.2

theorem same_read {B : Board n} {u : Key n} {x x' y : Square n}
    (h : readBits B u x = readBits B u x') (ha : accepts B u x y) : accepts B u x' y := by
  have he {a b : Fin n} (hs : (a,b) ∈ window B u) : x a b = x' a b :=
    congrFun h ⟨(a,b),hs⟩
  refine ⟨ha.1,fun b => ?_,fun a hd b hb => ?_⟩
  · have hs : (u.1,b) ∈ window B u := by
      rw [window,ite_eq_left ha.1]
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ b))
    rw [← he hs]
    exact ha.2.1 _
  have hs : (a,b) ∈ window B u := by
    rw [window,ite_eq_left ha.1]
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_image_of_mem _ hb⟩)
  rw [← he hs]
  exact ha.2.2 a hd b hb

theorem alphabet_size (B : Board n) (u : Key n) :
    Fintype.card (↥(window B u) → Letter) ≤ 2^(2050*n) := by
  rw [Fintype.card_fun, Fintype.card_coe]
  have he : Fintype.card Letter = 2^2 := by simp [Letter]
  rw [he,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := window_card B u; omega)

end LogRank.BlockLift
