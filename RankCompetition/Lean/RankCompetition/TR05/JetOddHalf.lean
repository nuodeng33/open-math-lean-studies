module

public import RankCompetition.TR05.JetOddHalfCost

/-!
For two odd dimensions use the upper half of their product. A primary
receiver followed by a terminal receiver suffices in every row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace OddHalf

variable {l q C : ℕ}

theorem limits (hl : 0 < l) (hc : 2*l+1+(2*q+1) ≤ C) (i : Fin (2*l+1)) :
    (net l q).n ((net l q).f i) + (net l q).slots i ≤ C ∧
    q ≤ 2*q+1-(net l q).n ((net l q).f i) ∧ q ≤ (net l q).low (2*q+1) i ∧
    2*q ≤ q*(net l q).gap C i := by
  have hs : (net l q).slots i ≤ q+1 := by rw [slot]; exact (bounds _).2
  have := span (q:=q) ((net l q).f i)
  have := span (q:=q) i
  have hg : 2 ≤ (net l q).gap C i := by unfold Net.gap; omega
  refine ⟨by omega,by omega,?_,?_⟩
  · unfold Net.low
    omega
  · rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hg

theorem flexible (hl : 0 < l) (hlq : l ≤ q) (hq : 2 ≤ q) (hc : 2*l+1+(2*q+1) ≤ C) :
    (net l q).Flexible (2*q+1) C ((2*l+1)*q+l+1) := by
  refine ⟨mass _ _,?_,?_,?_,second hl,?_,?_,fun i => (limits hl hc i).1,?_,?_,?_,?_,
    budget hl hlq hc⟩
  · rw [Fintype.card_fin]
    have := Nat.mul_le_mul_left (2*l+1) hq
    omega
  · intro i
    have := span (q:=q) i
    omega
  · intro i
    have := span (q:=q) i
    omega
  · intro i
    exact fun h => first hl i (mem_singleton.mp h).symm
  · intro i
    exact fun h => first hl (turn l i) (mem_singleton.mp h)
  · intro i
    rw [primary]
    have := crossed (q:=q) i
    change _ ≤ size q i
    have := bounds (q:=q) i
    omega
  · intro i
    exact .inl (by rw [incoming]; exact Subset.rfl)
  · intro i _
    obtain ⟨_,hw,hs,hg⟩ := limits hl hc i
    refine le_trans ?_ (Nat.mul_le_mul_right ((net l q).gap C i) (le_min hw hs))
    have := span (q:=q) i
    omega
  · intro i hr
    obtain ⟨_,hw,hs,hg⟩ := limits hl hc i
    obtain ⟨hr',hn⟩ := residual (q:=q) i
    have := hn hr
    refine ⟨q,hw,hs,by omega,?_,.inl (by omega)⟩
    rw [show (net l q).rem (2*q+1) i = 1 by omega,mul_one]
    omega

end OddHalf

theorem odd_half {A B C : ℕ} (ha : 3 ≤ A) (hab : A ≤ B) (hb : 5 ≤ B)
    (h₁ : A%2=1) (h₂ : B%2=1) (hc : A+B ≤ C) :
    ∃ D : Net (Fin A), D.Flexible B C ((A*B+1)/2) := by
  obtain ⟨l,rfl⟩ : ∃ l, A=2*l+1 := ⟨A/2,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q, B=2*q+1 := ⟨B/2,by omega⟩
  have he : ((2*l+1)*(2*q+1)+1)/2 = (2*l+1)*q+l+1 := by
    rw [mul_add,mul_one,mul_left_comm (2*l+1) 2 q]
    omega
  rw [he]
  exact ⟨_,OddHalf.flexible (by omega) (by omega) (by omega) hc⟩

end RankCompetition.TR05.Jet.Terminal
