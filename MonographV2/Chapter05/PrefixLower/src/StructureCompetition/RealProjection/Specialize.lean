module

public import StructureCompetition.RealProjection.Reduction
public import Mathlib.Topology.Algebra.Order.Polynomial

/-! Truncations handle all possible losses of leading terms after specialization. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {R : Type*} [CommRing R]

def cuts (p : R[X]) := (Finset.range (p.natDegree+1)).image (fun i => shorten^[i] p)

def Leads (p : R[X]) (x y : R →+* ℝ) :=
  ∀ q ∈ cuts p, SameSign (x q.leadingCoeff) (y q.leadingCoeff)

variable {p q : R[X]} {x y : R →+* ℝ}

lemma self_cut (p : R[X]) : p ∈ cuts p :=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),rfl⟩

lemma cuts_step (h : 0 < p.natDegree) : cuts (shorten p) ⊆ cuts p := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  have e := Finset.mem_range.mp hi
  have h' := shorten_lt h
  exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),Function.iterate_succ_apply _ _ _⟩

lemma Leads.initial (h : Leads p x y) : SameSign (x p.leadingCoeff) (y p.leadingCoeff) :=
  h p (self_cut p)

lemma Leads.step (h : Leads p x y) (hp : 0 < p.natDegree) : Leads (shorten p) x y :=
  fun q hq => h q (cuts_step hp hq)

lemma constant_zero (h : p.natDegree = 0) (hz : x p.leadingCoeff = 0) : p.map x = 0 := by
  rw [eq_C_of_natDegree_eq_zero h,Polynomial.map_C,← h,coeff_natDegree,hz,map_zero]

theorem Leads.resolve (h : Leads p x y) :
    (p.map x = 0 ∧ p.map y = 0) ∨
    ∃ q ∈ cuts p, q.natDegree ≤ p.natDegree ∧ x q.leadingCoeff ≠ 0 ∧
      q.map x = p.map x ∧ q.map y = p.map y := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hx : x p.leadingCoeff = 0
    · have hy := h.initial.zero.mp hx
      by_cases hd : p.natDegree = 0
      · exact Or.inl ⟨constant_zero hd hx,constant_zero hd hy⟩
      have hpos := Nat.pos_of_ne_zero hd
      have ht := shorten_lt hpos
      have hi := ih _ (ht.trans_eq hn) (h.step hpos) rfl
      rw [shorten_map hx,shorten_map hy] at hi
      rcases hi with e|⟨q,hq,hl,hc,h1,h2⟩
      · exact Or.inl e
      exact Or.inr ⟨q,cuts_step hpos hq,hl.trans (ht.trans_eq hn).le,hc,h1,h2⟩
    exact Or.inr ⟨p,self_cut p,hn.le,hx,rfl,rfl⟩

lemma ratio_sign {a b : ℝ} (h : 0 < a/b) : SameSign a b := by
  rcases div_pos_iff.mp h with h|h
  · exact SameSign.strict_pos h.1 h.2
  exact SameSign.strict_neg h.1 h.2

theorem Leads.ends (h : Leads p x y) :
    (∀ᶠ a in atTop, SameSign (value x a p) (value y a p)) ∧
    (∀ᶠ a in atBot, SameSign (value x a p) (value y a p)) := by
  rcases h.resolve with ⟨hx,hy⟩|⟨q,hq,_,hx,h1,h2⟩
  · simp only [value,hx,hy,eval_zero]
    exact ⟨Eventually.of_forall fun _ => SameSign.refl _,Eventually.of_forall fun _ => SameSign.refl _⟩
  have hs := h q hq
  have hy := hs.ne.mp hx
  have hd : (p.map x).degree = (p.map y).degree := by
    rw [← h1,← h2,degree_map_eq_of_leadingCoeff_ne_zero x hx,degree_map_eq_of_leadingCoeff_ne_zero y hy]
  have hr : 0 < (p.map x).leadingCoeff / (p.map y).leadingCoeff := by
    rw [← h1,← h2,leadingCoeff_map_of_leadingCoeff_ne_zero x hx,leadingCoeff_map_of_leadingCoeff_ne_zero y hy]
    apply div_pos_iff.mpr
    rcases hx.lt_or_gt with h0|h0
    · exact Or.inr ⟨h0,hs.2.mp h0⟩
    · exact Or.inl ⟨h0,hs.1.mp h0⟩
  exact ⟨((div_tendsto_atTop_leadingCoeff_div_of_degree_eq hd).eventually
      (lt_mem_nhds hr)).mono fun _ he => ratio_sign he,
    ((div_tendsto_atBot_leadingCoeff_div_of_degree_eq hd).eventually
      (lt_mem_nhds hr)).mono fun _ he => ratio_sign he⟩

end

end StructureCompetition.RealProjection
