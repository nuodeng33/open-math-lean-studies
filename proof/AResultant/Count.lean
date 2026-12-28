module

public import AResultant.Fibers
public import Mathlib.FieldTheory.Separable

/-! A-QUADRIC-INFINITY §2. Conditional exact cardinality on the open chart. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]

theorem one_common_root (f g : R[X]) (hf : f.natDegree ≤ 6) (hg : g.natDegree ≤ 5)
    (c u : R) (hfu : c ∣ f.eval u) (hgu : c ∣ g.eval u) : c ∣ resultant f g 6 5 := by
  obtain ⟨s, hs⟩ := factor_column (rows f g) (powers u) c (rows_vanish f g hf hg c u hfu hgu)
  have he : ((rows f g).updateCol 0 (combination (rows f g) (powers u))).det = (rows f g).det := by
    unfold combination
    rw [det_updateCol_sum]
    simp [powers]
  rw [← det_rows, ← he, hs, det_updateCol_smul]
  exact dvd_mul_right _ _

namespace Pencil
variable {K : Type*} [Field K] (p : Pencil K)

theorem Q_of_common (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative) {l u : K}
    (hc0 : p.c.eval l ≠ 0) (hu : p.common l u) : p.Q.eval l = 0 := by
  have hd : X - C l ∣ p.res := one_common_root p.f p.g p.f_le p.g_le (X - C l) (C u)
    (dvd_iff_isRoot.mpr hu.1) (dvd_iff_isRoot.mpr hu.2)
  have he : p.res.eval l = 0 := dvd_iff_isRoot.mp hd
  rw [p.factorization h hc, eval_mul, eval_pow] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc0)

theorem coprime_eval_ne_zero {f g : K[X]} (h : IsCoprime f g) {l : K} (hf : f.eval l = 0) :
    g.eval l ≠ 0 := by
  intro hg
  obtain ⟨a,b,hab⟩ := h
  have he := congrArg (evalRingHom l) hab
  simp [hf,hg] at he

def chartSolutions := {z : K × K // p.c.eval z.1 ≠ 0 ∧ p.common z.1 z.2}
def quotientRoots := {l : K // p.Q.eval l = 0}

def chartEquiv [IsAlgClosed K] (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (ha : p.axis ≠ 0) (hQc : IsCoprime p.Q p.c) (hsep : p.Q.Separable) :
    p.chartSolutions ≃ p.quotientRoots := by
  classical
  let F : p.chartSolutions → p.quotientRoots := fun z =>
    ⟨z.val.1, p.Q_of_common h hc z.property.1 z.property.2⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro x y eq
    have hl : x.val.1 = y.val.1 := congrArg Subtype.val eq
    have hy : p.common x.val.1 y.val.2 := hl.symm ▸ y.property.2
    apply Subtype.ext
    refine Prod.ext hl ?_
    exact p.unique_common_root h hc x.val.1 x.val.2 y.val.2 x.property.1
      (fun hQ => coprime_eval_ne_zero hsep hQ) x.property.2.1 x.property.2.2 hy.1 hy.2
  · intro l
    obtain ⟨u, hu⟩ := p.common_exists h hc l.val ha l.property
    exact ⟨⟨(l.val,u), coprime_eval_ne_zero hQc l.property, hu⟩, Subtype.ext rfl⟩

theorem card_chartSolutions [IsAlgClosed K] (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (ha : p.axis ≠ 0) (hQc : IsCoprime p.Q p.c) (hsep : p.Q.Separable) (hdeg : p.Q.natDegree = 22) :
    Nat.card p.chartSolutions = 22 := by
  classical
  have hn : p.Q ≠ 0 := by intro hz; simp [hz] at hdeg
  let e : p.quotientRoots ≃ ↥p.Q.roots.toFinset := {
    toFun := fun l => ⟨l.val, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr l.property)⟩
    invFun := fun l => ⟨l.val, (mem_roots hn).mp (Multiset.mem_toFinset.mp l.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    Nat.card p.chartSolutions = Nat.card p.quotientRoots := Nat.card_congr (p.chartEquiv h hc ha hQc hsep)
    _ = Nat.card ↥p.Q.roots.toFinset := Nat.card_congr e
    _ = p.Q.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = 22 := by rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdeg]

end Pencil
end
end MultiplicationBudget.AResultant
