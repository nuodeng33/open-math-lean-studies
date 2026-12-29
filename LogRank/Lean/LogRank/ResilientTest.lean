module

public import LogRank.ResilientScale

/-! A quantitative bit lower bound for arbitrary rectangular selections under arbitrary real-rank perturbations to another Boolean table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}
variable [Fintype X] [Fintype Y] {l : X ↪ Fin m} {e : Y ↪ Fin m} {G : X → Y → Bool}

theorem lower (h : Both F r g) (hr : (commMatrix F).rank = r)
    (hd : Error F l e G d) (hs : 0 < s) (hsr : s ≤ r) (hrt : r < 2*s)
    (hx : 2^t*(s-1) < Fintype.card X) (hy : 2^t*(s-1) < Fintype.card Y)
    (hz : t=0 → r ≤ Fintype.card X ∨ r ≤ Fintype.card Y)
    (ht : g*(d+(2^b+1)/2)+s+r ≤ g*s) :
    t+b < detCommComplexity G := by
  by_contra! hn
  obtain ⟨P,he,hp⟩ := (computes_iff _).mpr hn
  obtain ⟨i,j,A,B,hij,_,_,ha,hb,hc⟩ := surviving P hp univ univ
  rw [he] at hc
  rw [card_univ] at ha hb
  have hh : g*(s+r) < g*(r+d+(2^b+1)/2)+s+r := by
    rcases shape hs hrt hij ha hb hx hy hz with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact test h hr hd A B hs hsr hu (hs.trans_le hsr) le_rfl hv hc
    have hw := test h hr hd A B (hs.trans_le hsr) le_rfl hu hs hsr hv hc
    rw [add_comm r s] at hw
    omega
  rw [add_assoc r d,mul_add,mul_add g r] at hh
  omega

end LogRank.Resilient
