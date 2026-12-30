import KSFullEuler
import KSFullTower
import Mathlib.Tactic.FieldSimp

namespace KSGrid
open NineTable Finset KSTower

theorem multiplicities (i j : V) :
    (branchSize i j : ℤ) * branchRank i j = mass i j * 16^2 ∧
    ∀ s t, s < numSigns i → t < numSigns j →
      0 < euler i j s t ∧
      euler i j s t * ((li i * ri j:ℕ):ℤ)^4 = (8:ℤ)^(4-degree i j) * normSq i j s t := by
  have h := checkedEuler i j
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1,fun s t hs ht => h.2 s hs t ht⟩

theorem allRanks :
    (∑ x : (Σ p, Component p), branchRank x.1.1 x.1.2) = 7784628224 := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,geometryCounts,(multiplicities _ _).1,←sum_mul]
  have h := unscaledRank
  simp only [aggregate,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at h
  exact h

theorem labelCount : Fintype.card Labels = 16777216 := by
  simp [Labels,All,Fintype.card_prod]

theorem denominator (i j : V) :
    (branchSize i j : ℚ) * (Fintype.card (Padding (i,j)):ℚ) = 16777216 := by
  have h := Fintype.card_congr (tagEquiv (i,j))
  rw [labelCount,Fintype.card_prod,geometryCounts] at h
  exact_mod_cast h.symm

def tilt (S : Selection) : ℚ :=
   ∑ i : V, ∑ j : V, ((tangentSum i j:ℚ) / branchSize i j) *
         ((∑ b, bit (S (i,j) b) : ℤ):ℚ)

theorem actualTotal (S : Selection) :
    16777216 * tilt S = (total tangentSum (numerator S):ℚ) := by
  simp only [tilt,total,mul_sum,numerator,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have z := denominator i j
  have n : (branchSize i j:ℚ) ≠ 0 := by intro e; rw [e,zero_mul] at z; norm_num at z
  rw [←z]
  field_simp

theorem negative (S : Selection) (h : proper S) (hs : respects S) : tilt S < 0 := by
  have a := actualTotal S
  have b : (total tangentSum (numerator S):ℚ) < 0 := by exact_mod_cast weightedStrict S h hs
  linarith

theorem finiteLift {R : Type*} [Ring R] {D : Operations R} (g : Green D)
    (C : Corners g.pair Node) (E : Pieces C) (X Y : Diagram R)
    (ex : ∀ b i j, X b i j ∈ D.one ∧ D.d (X b i j) = 0)
    (ey : ∀ b i j, Y b i j ∈ D.one ∧ D.d (Y b i j) = 0)
    (hx : compatible g.pair signed X) (hy : compatible g.pair rev Y)
    (h : crosses g.pair X Y) (hs : C.supported (table X Y)) (hb : E.arrowClasses X Y) :
    ∃ B, B ∈ D.one ∧ D.d B + B*B = 0 ∧
      (∀ i j, height i ≤ height j → C.p i * (B * C.p j) = 0) ∧
      (∀ p q, Arrow p q → ∃ u, u ∈ D.zero ∧
                 C.p q * (B * C.p p) = table X Y q p + D.d u) ∧
      E.forced B ∧
      ∀ S, proper S → E.stableSelection B S → tilt S < 0 := by
  obtain ⟨B,hB,h₀,h₁,h₂,f,s⟩ := realize g C E X Y ex ey hx hy h hs hb
  refine ⟨B,hB,h₀,h₁,h₂,f,?_⟩
  intro S hp ht
  have a := actualTotal S
  have b : (total tangentSum (numerator S):ℚ) < 0 := by exact_mod_cast s S hp ht
  linarith

end KSGrid
