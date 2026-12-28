module

public import AResultant.Distinct
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The eliminant gives one nonzero chart root over each simple admissible parameter root. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section
namespace Pencil
variable {K : Type*} [Field K] (p : Pencil K)

def common (l u : K) : Prop := (p.f.eval (C u)).eval l = 0 ∧ (p.g.eval (C u)).eval l = 0

theorem common_exists [IsAlgClosed K] (h : p.Bounds)
    (hc : IsCoprime p.c p.c.derivative) (l : K) (ha : p.axis ≠ 0)
    (hQ : p.Q.eval l = 0) : ∃ u, p.common l u := by
  let F := p.f.map (evalRingHom l)
  let G := p.g.map (evalRingHom l)
  have hf6 : F.coeff 6 ≠ 0 := by
    change (p.f.map (evalRingHom l)).coeff 6 ≠ 0
    rw [coeff_map, p.coeff_f 6 (by decide)]
    simpa using ha
  have hfdeg : F.natDegree = 6 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_map_le.trans p.f_le) hf6
  have hf0 : F ≠ 0 := by intro e; simp [e] at hf6
  have hgdeg : G.natDegree ≤ 5 := natDegree_map_le.trans p.g_le
  have hr : resultant F G 6 5 = 0 := by
    change resultant (p.f.map (evalRingHom l)) (p.g.map (evalRingHom l)) 6 5 = 0
    rw [resultant_map_map]
    change p.res.eval l = 0
    rw [p.factorization h hc, eval_mul, hQ, mul_zero]
  rw [← hfdeg, resultant_eq_prod_eval F G 5 hgdeg (IsAlgClosed.splits F)] at hr
  have hp := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf0))
  obtain ⟨u, hu, huG⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hp)
  have huF := isRoot_of_mem_roots hu
  refine ⟨u, ?_, ?_⟩
  · have e : F.eval u = (p.f.eval (C u)).eval l := by
      dsimp [F]
      simpa using (eval_map_apply (p := p.f) (evalRingHom l) (C u))
    exact e.symm.trans huF
  · have e : G.eval u = (p.g.eval (C u)).eval l := by
      dsimp [G]
      simpa using (eval_map_apply (p := p.g) (evalRingHom l) (C u))
    exact e.symm.trans huG

theorem common_ne_zero {l u : K} (hc0 : p.c.eval l ≠ 0) (hk : p.κ ≠ 0)
    (hu : p.common l u) : u ≠ 0 := by
  intro e
  subst u
  have h := hu.1
  rw [C_0, ← coeff_zero_eq_eval_zero, p.coeff_f 0 (by decide)] at h
  simp [eval_mul, eval_pow, hc0, hk] at h

theorem common_unique [IsAlgClosed K] (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (l : K) (ha : p.axis ≠ 0) (hk : p.κ ≠ 0) (hc0 : p.c.eval l ≠ 0)
    (hQ : p.Q.eval l = 0) (hdQ : p.Q.derivative.eval l ≠ 0) :
    ∃! u, p.common l u ∧ u ≠ 0 := by
  obtain ⟨u, hu⟩ := p.common_exists h hc l ha hQ
  refine ⟨u, ⟨hu, p.common_ne_zero hc0 hk hu⟩, ?_⟩
  intro v hv
  exact p.unique_common_root h hc l v u hc0 (fun _ => hdQ) hv.1.1 hv.1.2 hu.1 hu.2

end Pencil
end
end MultiplicationBudget.AResultant
