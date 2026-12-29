module

public import RankCompetition.TR05.JetCopiesGrid
public import RankCompetition.TR05.JetCopiesCount

/-!
A single smaller-format rank test extends to any number of free additional factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Replicate
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

theorem extend (hn : ∀ j, 2 ≤ n j)
    (h : ExistsAt p S ((∏ j ∈ S, n j)/((∑ j ∈ S, (n j-1))+1)) k)
    (hh : 1 ≤ ∑ j ∈ S, (n j-1))
    (hr : r*(1+∑ j, (n j-1)) ≤ ∏ j, n j)
    (hc : (1+∑ j, (n j-1))*((∑ j, (n j-1))+k) ≤ ∏ j ∈ S, n j) :
    ∃ t u, r ≤ t ∧ ExistsAt p univ t u := by
  let h₀ := ∑ j ∈ S, (n j-1)
  let M := ∏ j ∈ S, n j
  let u := ∑ j ∈ Sᶜ, (n j-1)
  let v := ∏ j ∈ Sᶜ, n j
  have he : (∑ j, (n j-1)) = h₀+u := (sum_add_sum_compl S (fun j => n j-1)).symm
  have hm : (∏ j, n j) = v*M := (prod_mul_prod_compl S n).symm.trans (mul_comm _ _)
  rw [he,hm,add_comm 1] at hr
  rw [he,add_comm 1] at hc
  by_cases ht : S = univ
  · subst S
    have hb := (Nat.le_div_iff_mul_le (by omega : 0 < h₀+1)).mpr
      (show r*(h₀+1) ≤ M by
        have hw : u = 0 := by simp [u]
        have hv : v = 1 := by simp [v]
        rwa [hw,hv,add_zero,one_mul] at hr)
    exact ⟨_,_,hb,h⟩
  have hu : 1 ≤ u := by
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp (show Sᶜ ≠ ∅ by simpa using ht)
    exact (show 1 ≤ n i-1 by have := hn i;omega).trans
      (single_le_sum (f:=fun j => n j-1) (fun _ _ => Nat.zero_le _) hi)
  obtain ⟨t,ht,hs,hh,hc⟩ := repeat_count hh hu hc hr
  have hg := (h.down ht hh).grid (disjoint_compl_left (a:=S))
    (fun i _ => by have := hn i;omega) hc
  rw [show Sᶜ ∪ S = univ by ext j; simp] at hg
  exact ⟨_,_,hs,hg⟩

theorem big_product (hn : ∀ j, 2 ≤ n j) (i : Fin d) (hi : ∀ j, n j ≤ n i)
    (hc : 3 ≤ n i) (hh : (∑ j ∈ S, (n j - 1))+1 ≤ 3*n i)
    (ht : n i ≤ ∑ j ∈ Sᶜ, (n j-1))
    (hm : 16*(n i)^2 ≤ ∏ j ∈ S, n j) :
    (1+∑ j, (n j-1))^2 * n i ≤ ∏ j, n j := by
  have hu := extra hc (T:=Sᶜ) (n:=n) (fun j _ => by have := hn j;omega) (fun j _ => hi j) ht
  rw [← sum_add_sum_compl S (fun j => n j-1),← prod_mul_prod_compl S n,mul_comm (∏ j ∈ S, n j)]
  have hv := Nat.pow_le_pow_left (Nat.add_le_add_right hh (∑ j ∈ Sᶜ, (n j-1))) 2
  rw [show 1+((∑ j ∈ S, (n j-1))+∑ j ∈ Sᶜ, (n j-1)) =
      ((∑ j ∈ S, (n j-1))+1)+∑ j ∈ Sᶜ, (n j-1) by omega]
  refine (Nat.mul_le_mul_right _ (hv.trans hu)).trans ?_
  rw [mul_assoc, mul_assoc,← sq]
  exact Nat.mul_le_mul_left _ hm

end Replicate

end RankCompetition.TR05.Jet
