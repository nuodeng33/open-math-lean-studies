module

public import StructureCompetition.BinaryForms.InterlaceProduct

/-! Identify the left endpoints of selected arcs, retaining the representative at the left chart boundary. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

def leftMarks (b : ℝ) (S : Finset ℝ) := (insert b S).erase (b+π)

theorem CriticalFrame.left_card (h : CriticalFrame d P b S) :
    (leftMarks b S).card=d := by
  rw [leftMarks,Finset.card_erase_of_mem (Finset.mem_insert_of_mem h.end_mem),
    Finset.card_insert_of_notMem h.base_notMem,Nat.add_sub_cancel,h.size]

theorem CriticalFrame.left_product (h : CriticalFrame d P b S) (t : ℝ) :
    |traceForm d (rotor d P) t|=
      (d*topAmplitude d P/2)*∏ x∈leftMarks b S, 2*|sin (t-x)| := by
  have ne : b≠b+π := (show b<b+π by linarith [pi_pos]).ne
  rw [h.product,leftMarks,Finset.erase_insert_of_ne ne,
    Finset.prod_insert (fun hx => h.base_notMem (Finset.mem_of_mem_erase hx))]
  have he := Finset.mul_prod_erase S (fun x => 2*|sin (t-x)|) h.end_mem
  rw [←sub_sub,sin_sub_pi,abs_neg] at he
  rw [he]

theorem CriticalFrame.left_subset (h : CriticalFrame d P b S) :
    (fullArcs d P b S).image Prod.fst⊆leftMarks b S := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  have g := (arc_mem.mp hu).1
  exact Finset.mem_erase.mpr ⟨(g.lt.trans_le (h.bounds _ g.right).2).ne,g.left⟩

theorem CriticalFrame.arc_interlace (h : CriticalFrame d P b S)
    (ξ : ℝ × ℝ → ℝ) (hx : ∀ u∈fullArcs d P b S, ξ u∈Ioo u.1 u.2) :
    let A := fullArcs d P b S
    ∏ u∈A, ∏ t∈A.image Prod.fst, 2*|sin (ξ u-t)| ≤ 2^A.card := by
  classical
  let A := fullArcs d P b S
  have hs : A⊆gaps (insert b S) := Finset.filter_subset _ _
  obtain ⟨e,he⟩ := order_arcs hs
  by_cases hn : A.Nonempty
  case neg =>
    change ∏ u∈A, ∏ t∈A.image Prod.fst, 2*|sin (ξ u-t)| ≤ 2^A.card
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let _ : NeZero A.card := ⟨(Finset.card_pos.mpr hn).ne'⟩
  have hv := h.bounds
  have hh : Interlaced b (fun i => (e i).val.1) (fun i => ξ (e i).val) := by
    refine ⟨fun i => (hv _ (arc_mem.mp (e i).property).1.left).1,
      fun i => (hx _ (e i).property).1,fun i => (hx _ (e i).property).2.trans_le
        (hv _ (arc_mem.mp (e i).property).1.right).2,fun i j hij => ?_⟩
    exact (hx _ (e i).property).2.trans_le
      ((arc_mem.mp (e i).property).1.next _ (arc_mem.mp (e j).property).1.left (he hij))
  have hp (f : ℝ × ℝ → ℝ) :
      ∏ i, f (e i).val=∏ u∈A, f u :=
    (e.prod_comp (fun v => f v.val)).trans (Finset.prod_coe_sort A f)
  have hg (x : ℝ) : ∏ j, 2*|sin (x-(e j).val.1)| =
      ∏ t∈A.image Prod.fst, 2*|sin (x-t)| := by
    rw [Finset.prod_image (first_injective hs)]
    exact hp (fun u => 2*|sin (x-u.1)|)
  have hr := hh.product
  simp only [hg] at hr
  exact (hp (fun u => ∏ t∈A.image Prod.fst, 2*|sin (ξ u-t)|)).symm.trans_le hr

end
end StructureCompetition.BinaryForms
