module

public import RankCompetition.NR01.TransferOddSum

/-! Three positive entries have the same product only when
their values agree up to permutation, provided the polygon
order is coprime to six. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.OddPower
open Odd.Gon

variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Fin n

def amount (x : Cell n) := slack n x.1 x.2
def cosine (x : Cell n) := value n x.1 x.2
def triple (x y z : Cell n) : Triple := ⟨cosine x,cosine y,cosine z⟩

lemma two_perm (ho : Odd n) (hn : 3 ≤ n) {a b c d : Cell n}
    (he : amount a * amount b = amount c * amount d)
    (hz : amount a * amount b ≠ 0) : List.Perm [amount a,amount b] [amount c,amount d] := by
  have hc := two_products ho he hz
  rcases alternatives (mul_pos (by norm_num : (0:ℝ) < 2) (cos_pos hn)).ne' he hc with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2]
  exact List.Perm.swap _ _ _

lemma triple_left (x y z : Cell n) :
    (triple x y z).atLeft (cos (theta n)) = amount x*amount y*amount z := by
  simp [Triple.atLeft,triple,cosine,value,amount]

lemma triple_right (x y z : Cell n) :
    (triple x y z).atRight (cos (theta n)) =
      companion n x.1 x.2*companion n y.1 y.2*companion n z.1 z.2 := by
  unfold triple cosine value Triple.atRight companion
  dsimp only
  ring

lemma triple_made (ho : Odd n) (x y z : Cell n) : Triple.made n (triple x y z) :=
  ⟨entry_value ho _ _,entry_value ho _ _,entry_value ho _ _⟩

lemma first (ho : Odd n) (hn : 3 ≤ n) (h₃ : Nat.Coprime 3 n)
    {a b c x y z : Cell n} (he : amount a * amount b * amount c = amount x * amount y * amount z)
    (hz : amount a * amount b * amount c ≠ 0) :
    amount a = amount x ∨ amount a = amount y ∨ amount a = amount z := by
  have ht : (triple a b c).atLeft (cos (theta n)) = (triple x y z).atLeft (cos (theta n)) := by
    rwa [triple_left,triple_left]
  have hu : (triple a b c).atRight (cos (theta n)) = (triple x y z).atRight (cos (theta n)) := by
    rw [triple_right,triple_right]
    simpa [Fin.prod_univ_succ,mul_assoc] using product_transfer ho univ
      ![a.1,b.1,c.1] ![a.2,b.2,c.2] ![x.1,y.1,z.1] ![x.2,y.2,z.2]
      (by simpa [Fin.prod_univ_succ,mul_assoc,amount] using he)
      (by simpa [Fin.prod_univ_succ,mul_assoc,amount] using hz)
  have hh := Triple.match_first ho h₃ (entry_center ho) (cos_pos hn).ne'
    (triple_made ho _ _ _) (triple_made ho _ _ _) ht hu (by rwa [triple_left])
  simpa [triple,cosine,value,amount] using hh

theorem three_perm (ho : Odd n) (hn : 3 ≤ n) (h₃ : Nat.Coprime 3 n)
    {a b c x y z : Cell n} (he : amount a * amount b * amount c = amount x * amount y * amount z)
    (hz : amount a * amount b * amount c ≠ 0) :
    List.Perm [amount a,amount b,amount c] [amount x,amount y,amount z] := by
  have ha := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).1).1
  rw [mul_assoc] at hz
  have hbc := (mul_ne_zero_iff.mp hz).2
  rcases first ho hn h₃ he (by rwa [mul_assoc]) with e|e|e
  · rw [← e,mul_assoc,mul_assoc] at he
    rw [← e]
    exact .cons _ (two_perm ho hn (mul_left_cancel₀ ha he) hbc)
  · rw [← e,mul_comm (amount x),mul_assoc,mul_assoc] at he
    rw [← e]
    exact (List.Perm.cons _ (two_perm ho hn (mul_left_cancel₀ ha he) hbc)).trans (.swap _ _ _)
  rw [← e,mul_comm (amount x*amount y),mul_assoc] at he
  rw [← e]
  exact (List.Perm.cons _ (two_perm ho hn (mul_left_cancel₀ ha he) hbc)).trans
    ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))

end RankCompetition.NR01.Transfer.OddPower
