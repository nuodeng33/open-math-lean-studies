import RankCompetition.TR05.JetPlan
import RankCompetition.TR05.JetLiftMode

/-!
For the original induced-volume law it suffices to test ordinary tangent
independence after deleting a factor, together with a row count. A numerical
variant covers every admissible rank and needs no hypotheses on the
identifiability of a smaller format.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet

variable {d r : ℕ} {n : Fin d → ℕ}

def heightAt (n : Fin d → ℕ) (i : Fin d) := ∑ j ∈ univ.erase i, (n j-1)
def sizeAt (n : Fin d → ℕ) (i : Fin d) := ∏ j ∈ univ.erase i, n j

theorem count_at (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (i : Fin d) :
    0 < heightAt n i ∧ r*(n i + heightAt n i) ≤ n i * sizeAt n i := by
  have hs : 2 ≤ (univ.erase i).card := by simp;omega
  have hc := hn i
  constructor
  · obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (univ.erase i).card by omega)
    exact lt_of_lt_of_le (show 0 < n j - 1 by have := hn j;omega)
      (single_le_sum (f:=fun k => n k - 1) (fun _ _ => Nat.zero_le _) hj)
  have hp : n i + heightAt n i = 1 + ∑ j, (n j-1) := by
    unfold heightAt
    rw [← add_sum_erase _ _ (mem_univ i)]
    omega
  rw [hp,sizeAt,mul_prod_erase _ _ (mem_univ i)]
  exact ambient hd hn hr hg

theorem transpose_axis (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (i : Fin d)
    (ho : Ordinary (chart p (univ.erase i)) (whole r (n i)+1))
    (hc : r+(whole r (n i)+1)*(heightAt n i-1)+1 ≤ sizeAt n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨hh,ha⟩ := count_at hd hn hr hg i
  obtain ⟨b,hb,he,hf⟩ := plan_frame p (notMem_erase i univ) (hn i) hh hr ha ho hc
  rw [insert_erase (mem_univ i)] at hf
  apply of_frame p hd hn hr hg hb he.ge _ hf
  rw [Fintype.card_option,Fintype.card_fin,he]
  exact count_short (hn i) hr

theorem count_axis (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (i : Fin d)
    (ho : (whole r (n i)+heightAt n i)*(heightAt n i+1) < sizeAt n i)
    (hc : r+(whole r (n i)+1)*(heightAt n i-1)+1 ≤ sizeAt n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun j => ⟨0,by have := hn j; omega⟩
  refine transpose_axis p hd hn hr hg i (ordinary_small p (univ.erase i) ?_) hc
  intro j hj
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) ho
  unfold heightAt
  omega

theorem all_axis (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) (i : Fin d)
    (e : RoomForRows (n i) (heightAt n i) (sizeAt n i)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨hh,ha⟩ := count_at hd hn hr hg i
  have h : 0 < n i := by have := hn i;omega
  exact count_axis hd hn hr hg i (e.base h hh hr ha) (e.row h hh hr ha)

end RankCompetition.TR05.Jet
