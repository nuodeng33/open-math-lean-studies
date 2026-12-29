import RankCompetition.TR05.JetMaxBoundary
import RankCompetition.TR05.JetMaxGoal
import RankCompetition.TR05.JetResult
import RankCompetition.TR05.FourAll

/-!
For any order at least four, remove a largest factor. The only numerical
test in the transposed construction that remains is the (rounded) row
length. The boundary is included. All admissible ranks outside a narrow
interval at the dimension limit are covered.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open MaxAxis
variable {d r : ℕ} {n : Fin d → ℕ}

theorem largest (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hi : ∀ j, n j ≤ n i)
    (hc : r + (whole r (n i)+1)*(heightAt n i-1) ≤ sizeAt n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases hN : n i ≤ 4
  · exact four_all (by omega) hn hr hg (fun j => (hi j).trans hN)
  by_cases hl : r ≤ n i
  · exact one_large_dichotomy (by omega) hn hr hg i hl
  obtain ⟨hh,ha⟩ := count_at (by omega) hn hr hg i
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  have hu : FitsAt p (univ.erase i) (n i) 1 :=
    MaxAxis.complement p hn (by omega) (by simp;omega)
      (fun j _ => hi j) (fun j _ => by have := hn j;omega)
  rcases hc.eq_or_lt with he|hc
  · obtain ⟨f,s,hp,hb,he',hf⟩ := boundary p (notMem_erase i univ) (by omega) hh
      (by omega) ha he hu
    rw [insert_erase (mem_univ i)] at hf
    refine of_frame p (by omega) hn hr hg hp hb.ge ?_ hf
    rw [Fintype.card_option,Fintype.card_option,Fintype.card_fin,hb,he']
    exact count_short (hn i) hr
  exact transpose_axis p (by omega) hn hr hg i
    (hu.ordinary _ (Nat.succ_pos _) (complement_bound (by omega) hr ha)) hc

/-- All original ranks in these formats, and a uniform interval at the
bottom of the dimension range in every other format of order at least four. -/
theorem largest_range (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hi : ∀ j, n j ≤ n i)
    (h : r ≤ n i ∨ n i ∣ r ∨ heightAt n i ≤ whole r (n i)+1 ∨
      (heightAt n i-1)*(n i+(heightAt n i-1)) ≤ sizeAt n i ∨
      r*(n i+heightAt n i)+(n i-1)*(heightAt n i-1) ≤ n i*sizeAt n i+r) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨hh,ha⟩ := count_at (by omega) hn hr hg i
  have hN : 0 < n i := by have := hn i;omega
  rcases h with hl | h
  · exact one_large_dichotomy (by omega) hn hr hg i hl
  apply largest hd hn hr hg i hi
  by_contra! hc
  obtain ⟨hu,hv⟩ := last_count hN hr
  obtain ⟨ht,hk,_,hp,hq⟩ := row_mul hN hh (by rw [Nat.add_sub_cancel];exact hu) hv ha hc
  have hm : n i ∣ r := by omega
  obtain ⟨t,hem⟩ := hm
  have he : (whole r (n i)+1)*n i ≤ r := by
    rw [mul_comm] at hu
    have hx := Nat.lt_of_mul_lt_mul_left (hu.trans_eq hem)
    exact (Nat.mul_le_mul_right _ hx).trans_eq ((Nat.mul_comm _ _).trans hem.symm)
  omega


/-- Only the last few possible ranks need further consideration.
The size of that last interval depends only on the largest mode and
the sum of projective dimensions of the remaining modes. -/
theorem away_from_limit (hd : 4 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (i : Fin d) (hi : ∀ j, n j ≤ n i)
    (h : (r+min (n i-1) (heightAt n i-1))*(n i+heightAt n i) ≤ n i*sizeAt n i ∨
      r*(n i+2*(heightAt n i-1)) ≤ n i*sizeAt n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  apply largest_range hd hn hr hg i hi
  by_cases ht : r ≤ n i
  · exact Or.inl ht
  right;right;right;right
  obtain ⟨hh,_⟩ := count_at (by omega) hn hr hg i
  rcases h with h|h
  · rw [add_mul] at h
    suffices (n i-1)*(heightAt n i-1) ≤ min (n i-1) (heightAt n i-1)*(n i+heightAt n i)
      by omega
    rcases le_total (n i-1) (heightAt n i-1) with e|e
    · rw [min_eq_left e]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [min_eq_right e,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hx : r*(heightAt n i-1)+r=r*heightAt n i := by
    rw [← Nat.mul_succ,show (heightAt n i-1).succ=heightAt n i by omega]
  nlinarith only [h,hx,Nat.mul_le_mul_right (heightAt n i-1) (by omega : n i-1 ≤ r)]

end RankCompetition.TR05.Jet
