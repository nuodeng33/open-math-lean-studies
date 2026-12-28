module

public import SepData

@[expose] public section
noncomputable section
open Polynomial Matrix
namespace Perturbed.Separator
abbrev RP := Polynomial ℝ
def pl (L : List ℤ) : RP := hor L X
def basis (j : Fin 31) : RP := funcol j X
theorem evb (j : Fin 31) (x : ℝ) : (basis j).eval x=funcol j x := by
  have h := map_col (evalRingHom x) (X:RP) j
  simpa [basis] using h
private theorem bd (L : List ℤ) : (pl L).natDegree≤L.length-1 := by
  induction L with
  | nil => simp [pl,hor]
  | cons a xs ih =>
    cases xs with
    | nil => simp [pl,hor]
    | cons b ys =>
      change ((a:RP)+X*pl (b::ys)).natDegree≤(a::b::ys).length-1
      refine natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_le ..).trans ?_)
      simp only [natDegree_X,List.length_cons] at *
      omega

theorem degree_basis (j : Fin 31) : (basis j).natDegree≤30 := by
  have u : (pl cU).natDegree≤5 := bd cU
  have v : (pl cV).natDegree≤5 := bd cV
  have r : (pl cR).natDegree≤7 := bd cR
  by_cases h : j.val<7
  · unfold basis funcol
    simp only [h,ite_true]
    refine (natDegree_mul_le ..).trans ((Nat.add_le_add (natDegree_pow_le ..) (natDegree_pow_le ..)).trans ?_)
    have hu := Nat.mul_le_mul_left j.val u
    have hv := Nat.mul_le_mul_left (6-j.val) v
    change j.val*(pl cU).natDegree+(6-j.val)*(pl cV).natDegree≤30
    omega
  · unfold basis funcol
    simp only [h,ite_false]
    exact (natDegree_mul_le ..).trans (by have hx := natDegree_X_pow_le (R:=ℝ) (j.val-7);change (pl cR).natDegree+_≤30;omega)

theorem exists_repr (q : RP) (dq : q.natDegree≤30) :
    ∃ c : Fin 31 → ℝ, ∀ x : ℝ, q.eval x=∑ j, c j*funcol j x := by
  have sur := Matrix.mulVec_surjective_iff_isUnit.mpr (((mat ℝ).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr real_det))
  obtain ⟨c,h⟩ := sur (fun i : Fin 31 => q.eval (i.val:ℝ))
  let f := ∑ j : Fin 31, C (c j)*basis j
  have fdeg : f.natDegree≤30 := natDegree_sum_le_of_forall_le Finset.univ (fun j => C (c j)*basis j) (fun j _ => (natDegree_C_mul_le ..).trans (degree_basis j))
  have ef (x : ℝ) : f.eval x = ∑ j, c j *funcol j x := by simp [f,eval_finsetSum,evb]
  have eq : f=q := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin 31 => (i.val:ℝ)) (fun i j e => Fin.ext (Nat.cast_inj.mp e))
    · intro i
      rw [ef]
      simpa [Matrix.mulVec,dotProduct,mat,mul_comm] using congrFun h i
    simp; omega
  exact ⟨c,fun x => eq ▸ ef x⟩

private theorem scale_action {x y t : ℝ} (rx : hor cR x=0) (ry : hor cR y=0)
    (hu : hor cU x=t*hor cU y) (hv : hor cV x=t*hor cV y) (q : RP) (dq : q.natDegree≤30) :
    q.eval x=t^6*q.eval y := by
  obtain ⟨c,e⟩ := exists_repr q dq
  rw [e x,e y,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have f : funcol j x=t^6*funcol j y := by
    unfold funcol
    split
    · rename_i h
      have hh : j.val+(6-j.val)=6 := by omega
      have splitPow : t^6=t^j.val*t^(6-j.val) := by rw [←pow_add, hh]
      rw [hu,hv,mul_pow,mul_pow,splitPow]
      ring
    simp [rx,ry]
  rw [f]; ring

theorem separation {x y : ℝ} (rx : hor cR x=0) (ry : hor cR y=0) (ne : x≠y) :
    hor cU x*hor cV y - hor cV x*hor cU y ≠ 0 := by
  intro det0
  have nonzero (z : ℝ) (rz : hor cR z=0) : hor cU z≠0 ∨ hor cV z≠0 := by
    by_contra! h
    have no := scale_action rz rz (t:=0) (by simp [h.1]) (by simp [h.2]) (1:RP) (by simp)
    norm_num at no
  obtain nz | nz := nonzero y ry
  · let t := hor cU x / hor cU y
    have hu : hor cU x=t*hor cU y := by simp [t,nz]
    have hv : hor cV x=t*hor cV y := by dsimp [t];field_simp;linear_combination -det0
    have ht : t^6=1 := by simpa using (scale_action rx ry hu hv (1:RP) (by simp)).symm
    exact ne (by simpa [ht] using scale_action rx ry hu hv (X:RP) (by simp))
  · let t := hor cV x / hor cV y
    have hu : hor cU x=t*hor cU y := by dsimp [t];field_simp;linear_combination det0
    have hv : hor cV x=t*hor cV y := by simp [t,nz]
    have ht : t^6=1 := by simpa using (scale_action rx ry hu hv (1:RP) (by simp)).symm
    exact ne (by simpa [ht] using scale_action rx ry hu hv (X:RP) (by simp))
#print axioms separation
end Perturbed.Separator
