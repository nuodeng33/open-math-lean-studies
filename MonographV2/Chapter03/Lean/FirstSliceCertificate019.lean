import FirstSliceSmith019
import Mathlib.LinearAlgebra.Lagrange

/-! Finite polynomial identities for checking every d at once. The
first witness solves the system off the roots of q. The second handles
the roots of q, with multiplicities absorbed by a uniform power. This
also works if the column module has less than full rank. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice.Smith
noncomputable section
open scoped Polynomial
open Module
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]

section
variable {N : Submodule K[X] (I → K[X])} {n : ℕ}
  (b : Basis.SmithNormalForm N I n) (t : I → K[X])

theorem denominator (h : test b t) :
    ∃ q : K[X], q≠0 ∧ q • t ∈ N := by
  classical
  let q := ∏ j, b.a j
  have hq : q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _ hz
    have hr := b.snf j
    rw [hz,zero_smul] at hr
    exact b.bN.ne_zero j (Subtype.ext hr)
  refine ⟨q,hq,?_⟩
  rw [←b.bM.sum_repr t,Finset.smul_sum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ Set.range b.f
  · obtain ⟨j,rfl⟩ := hi
    have div : b.a j ∣ q := Finset.dvd_prod_of_mem (fun k => b.a k) (Finset.mem_univ j)
    obtain ⟨r,hr⟩ := div
    rw [hr,mul_smul,smul_comm (b.a j) r,smul_comm (b.a j) (b.bM.repr t (b.f j)),
      ← b.snf j]
    exact N.smul_mem _ (N.smul_mem _ (b.bN j).property)
  · rw [h.2 i hi,zero_smul,smul_zero]
    exact N.zero_mem
end

variable (M : Matrix I J K[X]) (t : I → K[X])

def certificate :=
  ∃ (q : K[X]) (v w : J → K[X]), q≠0 ∧ M.mulVec v=q • t ∧
    (∀ j, (w j).natDegree ≤ q.natDegree-1) ∧
    ∀ i, q ∣ (t i-M.mulVec w i)^(q.natDegree+1)

omit [Fintype I] in
/-- A common-denominator polynomial identity and a correction at its
zero locus work under every specialization to any field. -/
theorem specialize_patch {R : Type} [CommRing R]
    (A : Matrix I J R) (b : I → R) (φ : R →+* K)
    (q : R) (v w : J → R) (m : ℕ)
    (hv : A.mulVec v=q • b)
    (hw : ∀ i, q ∣ (b i-A.mulVec w i)^m) :
    ∃ y : J → K, (A.map φ).mulVec y=φ ∘ b := by
  by_cases hd : φ q=0
  · refine ⟨φ ∘ w,?_⟩
    funext i
    obtain ⟨u,hu⟩ := hw i
    have he := congrArg φ hu
    rw [map_pow,map_sub,map_mul,hd,zero_mul] at he
    have ew : φ (b i)=φ (A.mulVec w i) := sub_eq_zero.mp
      (Classical.byContradiction fun hn => pow_ne_zero _ hn he)
    rw [←RingHom.map_mulVec]
    exact ew.symm
  · refine ⟨(φ q)⁻¹ • (φ ∘ v),?_⟩
    rw [Matrix.mulVec_smul]
    funext i
    rw [Pi.smul_apply,smul_eq_mul,←RingHom.map_mulVec,hv,Pi.smul_apply,smul_eq_mul,map_mul]
    exact inv_mul_cancel_left₀ hd _

omit [Fintype I] in
theorem check (h : certificate M t) (d : K) :
    ∃ v : J → K, (M.map (ev d)).mulVec v=ev d ∘ t := by
  obtain ⟨q,v,w,_,hv,_,hw⟩ := h
  exact specialize_patch M t (ev d) q v w _ hv hw

theorem complete [IsAlgClosed K]
    (h : ∀ d, ∃ v : J → K, (M.map (ev d)).mulVec v=ev d ∘ t) :
    certificate M t := by
  classical
  have hs := (criterion t M).mp h
  obtain ⟨q,hq,hmem⟩ := denominator _ _ hs
  obtain ⟨v,hv⟩ := hmem
  let s := q.roots.toFinset
  choose u hu using h
  let w : J → K[X] := fun j => Lagrange.interpolate s id (fun d => u d j)
  refine ⟨q,v,w,hq,hv,?_,?_⟩
  · intro j
    have hdeg : (w j).natDegree ≤ s.card-1 :=
      Polynomial.natDegree_le_of_degree_le (Lagrange.degree_interpolate_le
        (v:=id) (fun d => u d j) (by intro _ _ _ _ he; exact he))
    exact hdeg.trans (Nat.sub_le_sub_right
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q)) 1)
  intro i
  apply (root_inclusion _ _).mp
  intro d hd
  have hd' : d ∈ s :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hd)
  have hw : ev d ∘ w=u d := by
    funext j
    exact Lagrange.eval_interpolate_at_node (v:=id) (fun y => u y j)
      (by intro _ _ _ _ he; exact he) hd'
  rw [map_sub,RingHom.map_mulVec,hw,hu,Function.comp_apply,sub_self]

theorem certificate_iff [IsAlgClosed K] : certificate M t ↔ diagonalTest t M := by
  rw [←criterion]
  exact ⟨check M t,complete M t⟩

#print axioms denominator
#print axioms specialize_patch
#print axioms check
#print axioms complete
#print axioms certificate_iff
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut.Slice.Smith
