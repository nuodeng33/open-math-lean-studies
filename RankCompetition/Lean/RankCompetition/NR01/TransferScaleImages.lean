module

public import RankCompetition.NR01.TransferScaleTriple

/-! Transport every determined term to a primitive power.
The support of every term is preserved. The transformed
entries still satisfy all rectangular identities and sum
exactly to the transformed target matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n k r : ℕ} {X : Fin r → Term n} {Y : Table n r}

structure Image (k : ℕ) (X : Fin r → Term n) (Y : Table n r) : Prop where
  relation : ∀ i l j, Rel n k ((X l).val i j) (Y i l j)
  support : ∀ i l j, Y i l j ≠ 0 ↔ (X l).val i j ≠ 0
  total : ∀ i j, ∑ l, Y i l j = scaled (k*theta n) (length i j)
  rank : ∀ i l j a b, Y i l j*Y a l b = Y i l b*Y a l j

theorem Gives.image (h : Gives X) (hn : 0 < n) (hk : Nat.Coprime k n)
    (hd : ∀ l, Regular k (X l)) : ∃ Y, Image k X Y := by
  have hs (i l j) : ∃ y, Rel n k ((X l).val i j) y := hd l i j
  choose Y hY using hs
  refine ⟨Y,hY,fun i l j => ?_,fun i j => ?_,fun i l j a b => ?_⟩
  · exact ⟨fun hy hx => hy ((hY i l j).zero hn hk hx),(hY i l j).nonzero hn hk⟩
  · exact (Rel.sum univ (fun l _ => hY i l j)).transfer (entry hn _ _ _) hn hk (h i j)
  exact ((hY i l j).mul (hY a l b)).transfer ((hY i l b).mul (hY a l j))
    hn hk (h.entries.rank _ _ _ _ _)

theorem Sparse.alternative (h : Sparse X) (hn : 0 < n) (hk : Nat.Coprime k n) :
    (∃ Y, Image k X Y) ∨ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬Regular k (X a) ∧ ¬Regular k (X b) ∧ ¬Regular k (X c) := by
  by_cases hd : ∀ l, Regular k (X l)
  · exact .inl (h.1.image hn hk hd)
  push Not at hd
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,c,hab,hac,hbc,hb,hc⟩ := h.triple hn hk ha
  exact .inr ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩

end RankCompetition.NR01.Transfer.Scale
