module
public import Ch6Upper.Plane56AxisAccess
public import Ch6Upper.Plane56AxisScale

@[expose] public section

/-! The projection omits precisely the rows 0, 1, 2. Correcting them
after a substitution leaves the entire observed error unchanged. -/
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def splice (x : BoundarySpace) (p : ℝ[X]) : BoundarySpace :=
  WithLp.toLp 2 fun i => if i.val < 3 then x i else p.coeff i.val

theorem splice_low (x : BoundarySpace) (p : ℝ[X]) {i : Fin 57} (h : i.val < 3) :
    splice x p i = x i := ite_eq_left h

theorem splice_high (x : BoundarySpace) (p : ℝ[X]) {i : Fin 57} (h : 3 ≤ i.val) :
    splice x p i = p.coeff i.val := ite_eq_right (Nat.not_lt.mpr h)

theorem restore_low (x : BoundarySpace) (p : ℝ[X]) (dp : p.natDegree ≤ 56)
    (h : p.coeff 56 ≠ 0) (hp : Output initial 8 p) : avoidDecode (splice x p) ∈ full56 := by
  obtain ⟨V,hV,hm⟩ := hp
  have h1 := program_contains hV initial_one
  have hX := program_contains hV initial_X
  have h2 := square_of_output hV hm h
  let r := p+C (x 0-p.coeff 0)+C (x 1-p.coeff 1)*X+C (x 2-p.coeff 2)*X^2
  have hr : r ∈ V :=
    V.add_mem (V.add_mem (V.add_mem hm (constant_in h1 _)) (mul_C_mem _ hX)) (mul_C_mem _ h2)
  have e : make (avoidDecode (splice x p)) = r := by
    ext j
    by_cases hj : j < 3
    · have hi : j < 57 := by omega
      have hget : (make (avoidDecode (splice x p))).coeff j = x ⟨j,hi⟩ :=
        (make_get (avoidDecode (splice x p)) ⟨j,hi⟩).trans
           (splice_low x p (i:=⟨j,hi⟩) hj)
      rw [hget]
      simp only [r,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
      interval_cases j <;> norm_num
    have h0 : j ≠ 0 := by omega
    have h1' : j ≠ 1 := by omega
    have h2' : j ≠ 2 := by omega
    have eq : r.coeff j = p.coeff j := by
      simp only [r,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
      simp [h0,h1',h2']
    rw [eq]
    by_cases up : j < 57
    · rw [show (make (avoidDecode (splice x p))).coeff j =
             avoidDecode (splice x p) ⟨j,up⟩ from make_get _ ⟨j,up⟩]
      exact splice_high x p (i:=⟨j,up⟩) (by dsimp; omega)
    · rw [make_high _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
  refine ⟨?_,V,hV,e.symm ▸ hr⟩
  have ht := make_get (avoidDecode (splice x p)) (56:Fin 57)
  exact ht.trans_ne ((splice_high x p (i:=56) (by decide)).trans_ne h)

def unscale (x : BoundarySpace) (s a : ℝ) (q : ℝ[X]) : ℝ[X] :=
  C (x 56 / s^56) * (taylor (-a) q).comp (C s * X)

theorem unscale_coeff (x : BoundarySpace) (s a : ℝ) (q : ℝ[X]) (i : ℕ) :
    (unscale x s a q).coeff i = x 56 / s^56 * ((taylor (-a) q).coeff i * s^i) := by
  rw [unscale,coeff_C_mul,comp_C_mul_X_coeff]

theorem unscale_cap (x : BoundarySpace) (s a : ℝ) (q : ℝ[X]) (dq : q.natDegree ≤ 56) :
    (unscale x s a q).natDegree ≤ 56 := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp,natDegree_taylor]
  exact (Nat.mul_le_mul dq ((Polynomial.natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
    (by decide)

theorem unscale_program (x : BoundarySpace) (s a : ℝ) (q : ℝ[X])
    (hq : Output initial 8 q) : Output initial 8 (unscale x s a q) := by
  obtain ⟨V,hV,hm⟩ := hq
  obtain ⟨W,hW,hw⟩ := physical_subst hV s (-a)
  refine ⟨W,hW,?_⟩
  rw [unscale,taylor_apply,comp_assoc,add_comp,X_comp,C_comp]
  exact mul_C_mem _ (hw _ hm)

#print axioms restore_low
#print axioms unscale_cap
#print axioms unscale_program
end
end Ch6Upper.Plane56.Axis
