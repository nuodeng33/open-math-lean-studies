module

public import StructureCompetition.PencilSelection.TallPeak

/-!
# The residual of a repeated doubled product

SEVEN-FLAG.md §1. Separate the common leading factor from the
two differences of lower products. All three old corrections
are retained, including the term from row elimination.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def previous (D : Finset ℕ) (a : ℕ) := (D.filter (fun j => j<a)).sup id

structure SameRow (V : Reg) (a : ℕ) (p : ℝ[X]) : Prop where
  mem : p ∈ V
  normal : p.Monic
  degree : p.natDegree = a

variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]}
  {a n : ℕ} {p q H : ℝ[X]}

theorem previous_lt (D : Finset ℕ) (ha : 0 < a) : previous D a < a :=
  (Finset.sup_lt_iff ha).mpr (fun _ hj => (Finset.mem_filter.mp hj).2)

theorem GateRows.column (h : GateRows V D e) (ha : a ∈ D) : SameRow V a (e a) :=
  ⟨h.stored _ ha,monic_of_natDegree_le_of_coeff_eq_one _ (h.bound _ ha) (h.top ha),h.degree ha⟩

theorem SameRow.top (hp : SameRow V a p) : p.coeff a = 1 := hp.degree ▸ hp.normal.coeff_natDegree

theorem SameRow.difference (hp : SameRow V a p) (hq : SameRow V a q) (h : GateRows V D e) :
    (p-q).natDegree ≤ previous D a := by
  have hd := natDegree_sub_le (p := p) (q := q)
  rw [hp.degree,hq.degree,max_self] at hd
  by_cases hn : p-q = 0
  · simp [hn]
  have hl : (p-q).natDegree < a := hd.lt_of_ne (fun he =>
    leadingCoeff_ne_zero.mpr hn (by rw [← coeff_natDegree,he,coeff_sub,hp.top,hq.top,sub_self]))
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨h.shape _ (V.sub_mem hp.mem hq.mem) hn,hl⟩)

theorem SameRow.product_degree (hp : SameRow V a p) (hq : SameRow V a q) :
    (p*q).natDegree = 2*a := by
  rw [hp.normal.natDegree_mul hq.normal,hp.degree,hq.degree,two_mul]

theorem GateRows.repeated (h : GateRows V D e) (hv : Program initial n V)
    (ht : Tall D a) (ha : 0 < a) (hp : SameRow V a p) (hq : SameRow V a q)
    (H : ℝ[X]) :
    ∃ u v w : ℝ[X], SameRow V a u ∧ SameRow V a v ∧ w ∈ V ∧ w.natDegree ≤ a ∧
      rowRemainder D e (p*q) = H*((p-u)+(q-v))+
        ((p-H)*(q-H)-(u-H)*(v-H))+w := by
  obtain ⟨U,_,_,hi,_,u,hu,v,hv',hm,hn',hd,he,hprod⟩ := h.peak hv ht ha
  have h₁ : SameRow V a u := ⟨hi hu,hm,hd⟩
  have h₂ : SameRow V a v := ⟨hi hv',hn',he⟩
  let w := u*v-rowProjection D e (p*q)
  have hw : w ∈ V := V.sub_mem hprod (h.proj_mem _)
  refine ⟨u,v,w,h₁,h₂,hw,?_,?_⟩
  · have hl : SameRow V (2*a) (u*v) :=
      ⟨hprod,hm.mul hn',h₁.product_degree h₂⟩
    have hg : (rowProjection D e (p*q)).coeff (2*a) = 1 := by
      have hzero := h.rem_zero (p*q) ht.1
      rw [rowRemainder,coeff_sub,sub_eq_zero] at hzero
      rw [← hzero,← hp.product_degree hq,(hp.normal.mul hq.normal).coeff_natDegree]
    have heq : w.natDegree ≠ 2*a := by
      intro heq
      have hne : w ≠ 0 := by intro h; rw [h,natDegree_zero] at heq; omega
      apply leadingCoeff_ne_zero.mpr hne
      rw [← coeff_natDegree,heq,show w = u*v-rowProjection D e (p*q) from rfl,
        coeff_sub,hl.top,hg,sub_self]
    exact (h.two_levels ht _ hw).resolve_right heq
  unfold rowRemainder w
  ring

end
end StructureCompetition.PencilSelection
