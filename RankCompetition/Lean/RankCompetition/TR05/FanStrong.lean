module

public import RankCompetition.TR05.FanRobust
public import RankCompetition.TR05.FanSupply

/-!
Embed a binary code tolerating six corruptions directly into
the chart, one bit per mode. No repeated copies are needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

def Chance (N m : ℕ) := N^3 * 16^6 * 49^m < 64^m

theorem strong {N : ℕ} (p : Full n) (hn : ∀ i, 2 ≤ n i)
    (hh : Chance N S.card) : Supply p S N := by
  intro W _ o hw
  let _ : Nonempty W := ⟨o⟩
  obtain ⟨f,hf⟩ := Robust.separate W S.card (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 3))) hh)
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  have alt (k : S) : ∃ t : Fin (n k), t ≠ p k := by
    obtain ⟨t,_,ht⟩ := exists_mem_ne
      (show 1 < (univ : Finset (Fin (n k))).card by simpa using (show 1 < n k from hn k)) (p k)
    exact ⟨t,ht⟩
  choose t ht using alt
  let a (x : W) : Cell n S := fun j => if f x (e j) = f o (e j) then p j else t j
  have ha (x y : W) (j : S) (he : f x (e j) ≠ f y (e j)) : a x j ≠ a y j := by
    unfold a
    split <;> split
    · exact False.elim (he (by grind))
    · exact (ht _).symm
    · exact ht _
    rename_i hx hy
    exact False.elim ((show ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False from by decide)
      _ _ _ he hx hy)
  refine ⟨a,?_,by funext j; simp [a,origin]⟩
  intro x y z hy hz F hF
  obtain ⟨j,hj,h₁,h₂⟩ := hf x y z hy hz (F.image e) (card_image_le.trans hF)
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,fun hi => hj (mem_image_of_mem e hi),ha _ _ _ h₁,ha _ _ _ h₂⟩

end RankCompetition.TR05.Fan
