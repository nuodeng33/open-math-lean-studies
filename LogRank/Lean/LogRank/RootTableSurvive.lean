module

public import LogRank.RootTableMonochrome

/-! The same parent rectangle works under all subsequent choices of large subrectangles, in both orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

open Abundant

def Persistent (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (k : ℕ) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
  ∀ A' ⊆ A, ∀ B' ⊆ B, A.card ≤ 2^k*A'.card → B.card ≤ 2^k*B'.card →
    Stuck (block f A' B') k

omit [Fintype I] in
theorem side [Nonempty X] [Nonempty Y]
    (hu : 8 ≤ u) (hh : height r ≤ u)
    (hb : Balanced (Function.swap f) (2^(8*(256*u^3))) (2*(r+1))) :
    ¬ ColumnCost.Affordable f u := by
  intro hi
  obtain ⟨_,_,_,_,hk,hq,ha,hs,hw⟩ := hi.pays hu hh
  exact ColumnCost.excludes hb hk hq ha hs hw

def threshold (r k : ℕ) := Cascade.price r (k + (8 * (256 * (16*k^2)^3) + 3)) 0

omit [Fintype I] in
theorem persistent (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ k)
    (hn : threshold r k < detCommComplexity f) :
    ∃ (L J : Type) (_ : Fintype L) (_ : Fintype J) (l : L ↪ X) (e : J ↪ Y)
      (A : Finset L) (B : Finset J),
      Persistent (fun i j => f (l i) (e j)) A B k := by
  let p := 16*k^2
  obtain ⟨hu,hp,hk,ht,hv,hb⟩ := fees hh
  obtain ⟨L,J,_,_,l,e,_,m,A,B,_,hm,hc⟩ :=
    Cascade.witness hr (a := r+1) (p := k + (8 * (256*p^3) + 3))
      (j := 0) (by simp; omega) hn
  have hx := Cascade.uniform hc (Nat.succ_pos r) hm
  have hy := Cascade.uniform hc.swap (Nat.succ_pos r) hm
  refine ⟨L,J,inferInstance,inferInstance,l,e,A,B,hc.left.nonempty,hc.right.nonempty,?_⟩
  intro A' hA B' hB h₁ h₂

  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (hc.left.nonempty.card_pos.trans_le h₁))).to_subtype
  let _ := (Finset.card_pos.mp (Nat.pos_of_mul_pos_left
    (hc.right.nonempty.card_pos.trans_le h₂))).to_subtype
  let g := block (fun i j => f (l i) (e j)) A' B'
  have hg : (commMatrix g).rank ≤ r := (rank_pullInputs f
    (fun i : ↥A' => l i) (fun j : ↥B' => e j)).trans hr
  have hs : (commMatrix (Function.swap g)).rank ≤ r := by
    change ((commMatrix g)ᵀ).rank ≤ _
    rwa [rank_transpose]
  exact ⟨panel hg hk hk ht hv hb (side hu hp (hy.balance hB hA h₂ h₁)),
    panel hs hk hk ht hv hb (side hu hp (hx.balance hA hB h₁ h₂))⟩

end LogRank.RootTable
