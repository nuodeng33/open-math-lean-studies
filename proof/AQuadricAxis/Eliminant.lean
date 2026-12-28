module

public import AQuadricResultant.Eval

/-! Fixed-degree eliminants for the two affine axes. The first polynomial
in each pair has degree exactly two after specialization (given the
indicated nonzero coefficient), so no degree-padding zero is mistaken
for a common root. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricAxis
open Polynomial AQuadricResultant
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

def uF (p : AResultant.Pencil K) : K[X][X] := ofFn 3 ![p.b,0,C p.κ]
def uG (p : AResultant.Pencil K) : K[X][X] :=
  ofFn 3 ![p.c.derivative*p.a₁,p.c.derivative*p.J+p.a₀.derivative,p.b.derivative]

def wF (p : AResultant.Pencil K) : K[X][X] := ofFn 3 ![p.a₁,2*p.a₂,C p.axis]
def wG (p : AResultant.Pencil K) : K[X][X] :=
  ofFn 4 ![p.c.derivative*p.b,p.c.derivative*p.J+p.a₀.derivative,
    C p.mixed*p.c.derivative+p.a₁.derivative,p.a₂.derivative]

def uResultant (p : AResultant.Pencil K) : K[X] := resultant (uF p) (uG p) 2 2
def wResultant (p : AResultant.Pencil K) : K[X] := resultant (wF p) (wG p) 2 3

theorem uF_eval (p : AResultant.Pencil K) (l w : K) :
    ((uF p).eval (C w)).eval l = p.b.eval l+p.κ*w^2 := by
  rw [uF,eval_ofFn_eval]
  simp [Fin.sum_univ_succ]

theorem uG_eval (p : AResultant.Pencil K) (l w : K) :
    ((uG p).eval (C w)).eval l =
      p.c.derivative.eval l*p.a₁.eval l+
      (p.c.derivative.eval l*p.J.eval l+p.a₀.derivative.eval l)*w+
      p.b.derivative.eval l*w^2 := by
  rw [uG,eval_ofFn_eval]
  simp [Fin.sum_univ_succ,eval_add,eval_mul]
  ring

theorem wF_eval (p : AResultant.Pencil K) (l u : K) :
    ((wF p).eval (C u)).eval l = p.a₁.eval l+2*p.a₂.eval l*u+p.axis*u^2 := by
  rw [wF,eval_ofFn_eval]
  simp [Fin.sum_univ_succ,eval_mul]
  ring

theorem wG_eval (p : AResultant.Pencil K) (l u : K) :
    ((wG p).eval (C u)).eval l =
      p.c.derivative.eval l*p.b.eval l+
      (p.c.derivative.eval l*p.J.eval l+p.a₀.derivative.eval l)*u+
      (p.mixed*p.c.derivative.eval l+p.a₁.derivative.eval l)*u^2+
      p.a₂.derivative.eval l*u^3 := by
  rw [wG,eval_ofFn_eval]
  simp [Fin.sum_univ_succ,eval_add,eval_mul]
  ring

theorem uF_map_degree (p : AResultant.Pencil K) (hk : p.κ ≠ 0) (l : K) :
    ((uF p).map (evalRingHom l)).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_map_le.trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _))
  · rw [coeff_map,uF,ofFn_coeff_eq_val_of_lt _ (by decide : 2 < 3)]
    simpa using hk

theorem wF_map_degree (p : AResultant.Pencil K) (ha : p.axis ≠ 0) (l : K) :
    ((wF p).map (evalRingHom l)).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_map_le.trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _))
  · rw [coeff_map,wF,ofFn_coeff_eq_val_of_lt _ (by decide : 2 < 3)]
    simpa using ha

theorem resultant_eval_iff [IsAlgClosed K] (f g : K[X][X]) (m n : ℕ) (l : K)
    (hm : 0 < m) (hf : (f.map (evalRingHom l)).natDegree = m)
    (hg : (g.map (evalRingHom l)).natDegree ≤ n) :
    (resultant f g m n).eval l = 0 ↔
      ∃ x : K, (f.eval (C x)).eval l = 0 ∧ (g.eval (C x)).eval l = 0 := by
  let F := f.map (evalRingHom l)
  let G := g.map (evalRingHom l)
  have hFne : F ≠ 0 := by
    intro hz
    change F.natDegree = m at hf
    rw [hz,natDegree_zero] at hf
    omega
  have hr : (resultant f g m n).eval l = F.leadingCoeff^n*(F.roots.map G.eval).prod := by
    change evalRingHom l (resultant f g m n) = _
    rw [←resultant_map_map]
    change resultant F G m n = _
    rw [←hf,resultant_eq_prod_eval F G n hg (IsAlgClosed.splits F)]
  have hF (x : K) : F.eval x = (f.eval (C x)).eval l := by
    dsimp [F]
    simpa using (eval_map_apply (p := f) (evalRingHom l) (C x))
  have hG (x : K) : G.eval x = (g.eval (C x)).eval l := by
    dsimp [G]
    simpa using (eval_map_apply (p := g) (evalRingHom l) (C x))
  rw [hr]
  constructor
  · intro hz
    have hprod := (mul_eq_zero.mp hz).resolve_left
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hFne))
    obtain ⟨x,hx,hgx⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
    exact ⟨x,(hF x).symm.trans (isRoot_of_mem_roots hx),(hG x).symm.trans hgx⟩
  · rintro ⟨x,hx,hgx⟩
    have hroot : F.IsRoot x := (hF x).trans hx
    have hmem : 0 ∈ F.roots.map G.eval :=
      Multiset.mem_map.mpr ⟨x,(mem_roots hFne).mpr hroot,(hG x).trans hgx⟩
    rw [Multiset.prod_eq_zero_iff.mpr hmem,mul_zero]

theorem uResultant_eval_iff [IsAlgClosed K] (p : AResultant.Pencil K)
    (hk : p.κ ≠ 0) (l : K) : (uResultant p).eval l = 0 ↔
      ∃ w : K, ((uF p).eval (C w)).eval l = 0 ∧ ((uG p).eval (C w)).eval l = 0 :=
  resultant_eval_iff (uF p) (uG p) 2 2 l (by decide) (uF_map_degree p hk l)
    (natDegree_map_le.trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)))

theorem wResultant_eval_iff [IsAlgClosed K] (p : AResultant.Pencil K)
    (ha : p.axis ≠ 0) (l : K) : (wResultant p).eval l = 0 ↔
      ∃ u : K, ((wF p).eval (C u)).eval l = 0 ∧ ((wG p).eval (C u)).eval l = 0 :=
  resultant_eval_iff (wF p) (wG p) 2 3 l (by decide) (wF_map_degree p ha l)
    (natDegree_map_le.trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)))

end
end MultiplicationBudget.AQuadricAxis
