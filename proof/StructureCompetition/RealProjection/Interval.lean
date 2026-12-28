module

public import StructureCompetition.RealProjection.Signs

/-! A recursive interval test from the signs of all formal derivatives. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {a b z : ℝ}

lemma slope_match {p : ℝ[X]} (h : a < b) :
    ∃ t ∈ Ioo a b, SameSign (p.eval b - p.eval a) ((derivative p).eval t) := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun x => p.eval x)
    (fun x => (derivative p).eval x) h p.differentiable.continuous.continuousOn
    (fun x _ => p.hasDerivAt x)
  refine ⟨t,ht,?_⟩
  rw [he]
  have hp := sub_pos.mpr h
  exact ⟨(div_pos_iff_of_pos_right hp).symm,by rw [div_lt_iff₀ hp,zero_mul]⟩

lemma between_ordered {p : ℝ[X]} {r : ℝ} (h : z ∈ Ioo a b)
    (hd : ∀ t ∈ Ioo a b, SameSign r ((derivative p).eval t)) :
    p.eval z = p.eval a ∧ p.eval z = p.eval b ∨
      p.eval z ∈ uIoo (p.eval a) (p.eval b) := by
  obtain ⟨s,hs,he⟩ := slope_match (p := p) h.1
  obtain ⟨t,ht,hf⟩ := slope_match (p := p) h.2
  have h1 := he.trans (hd s ⟨hs.1,hs.2.trans h.2⟩).symm
  have h2 := hf.trans (hd t ⟨h.1.trans ht.1,ht.2⟩).symm
  have h3 := h1.trans h2.symm
  unfold SameSign at h3
  rcases lt_trichotomy (p.eval z) (p.eval a) with h'|h'|h'
  · right
    have hb : p.eval b < p.eval z := by grind
    rw [uIoo_comm,uIoo_of_lt (hb.trans h')]
    exact ⟨hb,h'⟩
  · exact Or.inl ⟨h',by grind⟩
  right
  have hb : p.eval z < p.eval b := by grind
  rw [uIoo_of_lt (h'.trans hb)]
  exact ⟨h',hb⟩

lemma between_values {p : ℝ[X]} {r : ℝ} (h : z ∈ uIoo a b)
    (hd : ∀ t ∈ uIoo a b, SameSign r ((derivative p).eval t)) :
    p.eval z = p.eval a ∨ p.eval z ∈ uIoo (p.eval a) (p.eval b) := by
  rcases le_total a b with e|e
  · rw [uIoo_of_le e] at h hd
    exact (between_ordered h hd).imp_left And.left
  rw [uIoo_of_ge e] at h hd
  rw [uIoo_comm (p.eval a)]
  exact (between_ordered h hd).imp_left And.right

variable {R : Type*} [CommRing R]

def value (x : R →+* ℝ) (t : ℝ) (p : R[X]) : ℝ := (p.map x).eval t

def Match (B : Finset R[X]) (x : R →+* ℝ) (a : ℝ) (y : R →+* ℝ) (b : ℝ) :=
  ∀ q ∈ B, SameSign (value x a q) (value y b q)

def Weak (B : Finset R[X]) (x : R →+* ℝ) (a b : ℝ) :=
  ∀ q ∈ B, Compatible (value x a q) (value x b q)

def Full (B : Finset R[X]) := ∀ q ∈ B, derivative q ∈ B

variable {B : Finset R[X]} {x y : R →+* ℝ}

theorem Full.segment (hf : Full B) (h : Weak B x a b) (hz : z ∈ uIoo a b) :
    Match B x a x z := by
  intro q hq
  induction n : q.natDegree using Nat.strong_induction_on generalizing q z with
  | ind n ih =>
    by_cases hq0 : q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hq0]
      simp only [value,map_C,eval_C]
      exact SameSign.refl _
    have hd (t) (ht : t ∈ uIoo a b) :
        SameSign (value x a (derivative q)) ((derivative (q.map x)).eval t) := by
      rw [derivative_map]
      exact ih _ ((natDegree_derivative_lt hq0).trans_eq n) ht _
        (hf q hq) rfl
    rcases between_values hz hd with e|e
    · unfold value
      rw [e]
    exact (h q hq).between e

end

end StructureCompetition.RealProjection
