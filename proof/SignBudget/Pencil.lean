module

public import SignBudget.Characters

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

open Matrix MvPolynomial

variable {r : ℕ}

/-- One common odd exponent, strictly larger than every derivative degree. -/
def boxSize (F : Form r) :=
  2 * (Finset.univ.sup fun i : Fin r => (pderiv i F).totalDegree) + 1

theorem box_odd (F : Form r) : Odd (boxSize F) := ⟨_,rfl⟩
theorem box_pos (F : Form r) : 0 < boxSize F := by unfold boxSize; omega

def gradRules (F : Form r) : Rules (boxSize F) r where
  support i := insert 0 (pderiv i F).support
  small i a ha := by
    rcases Finset.mem_insert.mp ha with rfl|h
    · rw [map_zero]
      exact box_pos F
    · have hd : a.degree ≤ (pderiv i F).totalDegree := MvPolynomial.le_totalDegree h
      have ht := hd.trans (Finset.le_sup
        (f := fun i => (pderiv i F).totalDegree) (Finset.mem_univ i))
      unfold boxSize
      omega

abbrev Box (F : Form r) := Grid (boxSize F) r

def origin (F : Form r) : Box F := fun _ => ⟨0,box_pos F⟩
def startVec (F : Form r) : Box F → ℝ := Pi.single (origin F) 1

theorem nf_origin (F : Form r) {R : Type} [CommRing R] (w : Fin r → Word r → R) :
    (gradRules F).nf w 0 = Pi.single (origin F) 1 := by
  have h : code (origin F) = 0 := by ext; rfl
  rw [← h,Rules.nf_small]

def weights (F : Form r) (s : ℝ) (i : Fin r) (a : Word r) :=
  (rhs (boxSize F) F s i).coeff a

def weightPolys (F : Form r) (i : Fin r) (a : Word r) : ℝ[X] :=
  Polynomial.C (if a=0 then 1 else 0) -
    Polynomial.X * Polynomial.C ((pderiv i F).coeff a / leading (boxSize F) i)

theorem weightPolys_eval (F : Form r) (s : ℝ) (i : Fin r) (a : Word r) :
    Polynomial.eval s (weightPolys F i a) = weights F s i a := by
  simp only [weightPolys,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_X,weights,rhs,AddMonoidAlgebra.coeff_sub,sub_apply,coeff_one,coeff_C_mul]
  ring

theorem solves_iff (F : Form r) (s : ℝ) (z : Fin r → ℝ) :
    (gradRules F).solves (weights F s) z ↔ stationary (boxSize F) F s z := by
  apply forall_congr'
  intro i
  apply iff_of_eq
  congr 1
  rw [Finset.sum_coe_sort (gradRules F |>.support i)
    (fun a => weights F s i a * monomialValue z a), MvPolynomial.eval_eq']
  symm
  apply Finset.sum_subset
  · intro a ha
    contrapose ha
    rw [notMem_support_iff]
    change a ∉ insert 0 (pderiv i F).support at ha
    simp only [Finset.mem_insert,not_or] at ha
    simp [rhs,coeff_C_mul,coeff_one,ha.1, notMem_support_iff.mp ha.2]
  · intro a _ ha
    rw [notMem_support_iff.mp ha,zero_mul]

/-- Multiplication by G+sF in the finite stationary algebra. All entries
are univariate polynomials in s. Support is fixed before specialization. -/
def pencil (F : Form r) : Matrix (Box F) (Box F) ℝ[X] :=
  ∑ a ∈ (penalty (boxSize F) r).support ∪ F.support,
    (Polynomial.C ((penalty (boxSize F) r).coeff a) + Polynomial.X * Polynomial.C (F.coeff a)) •
      (gradRules F).action (weightPolys F) a

theorem pencil_eval (F : Form r) (s : ℝ) :
    (pencil F).map (Polynomial.eval s) =
      (gradRules F).polyAction (weights F s) (RingHom.id ℝ) (objective (boxSize F) F s) := by
  let U := (penalty (boxSize F) r).support ∪ F.support
  let D := objective (boxSize F) F s
  have hh : D.support ⊆ U := by
    intro a h
    contrapose h
    simp only [U,Finset.mem_union,not_or,notMem_support_iff] at h
    rw [notMem_support_iff]
    simp [D,objective,coeff_C_mul,h.1,h.2]
  have hm (a : Word r) :
      ((gradRules F).action (weightPolys F) a).map (Polynomial.eval s) =
        (gradRules F).action (weights F s) a := by
    have h := (gradRules F).action_map (weightPolys F) (Polynomial.evalRingHom s) a
    simpa only [Polynomial.coe_evalRingHom,weightPolys_eval] using h
  rw [Rules.polyAction, Finset.sum_subset hh (by
    intro a _ h
    change (RingHom.id ℝ) (D.coeff a) • _ = _
    rw [notMem_support_iff.mp h,map_zero,zero_smul])]
  ext i j
  simp only [pencil,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_finsetSum,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X, RingHom.id_apply,objective,AddMonoidAlgebra.coeff_add,add_apply,coeff_C_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hm]
  rfl

theorem pencil_value {F : Form r} {s : ℝ} {z : Fin r → ℝ}
    (hz : stationary (boxSize F) F s z) :
    ((pencil F).map (Polynomial.eval s)).charpoly.eval (eval z (objective (boxSize F) F s)) = 0 := by
  rw [pencil_eval]
  exact Rules.char_root_of_solution _ _ ((solves_iff F s z).mpr hz) _

theorem pencil_real {F : Form r} {s x : ℝ}
    (hK : (krylov ((pencil F).map (Polynomial.eval s)) (startVec F)).det ≠ 0)
    (hx : ((pencil F).map (Polynomial.eval s)).charpoly.eval x = 0) :
    ∃ z, stationary (boxSize F) F s z ∧ eval z (objective (boxSize F) F s) = x := by
  rw [pencil_eval] at hx hK
  have he : startVec F = (gradRules F).nf (weights F s) 0 := (nf_origin _ _).symm
  rw [he] at hK
  obtain ⟨z,hz,h⟩ := Rules.solution_of_char_root _ _ _ hK hx
  exact ⟨z,(solves_iff _ _ _).mp hz,h⟩

theorem pencil_start (F : Form r) (g : Box F) :
    ∃ v : Box F → ℂ, v ᵥ* (((pencil F).map (Polynomial.eval 0)).map (algebraMap ℝ ℂ)) =
      gridValue g • v ∧ v ⬝ᵥ ((algebraMap ℝ ℂ) ∘ startVec F) = 1 := by
  let w (i : Fin r) (a : Word r) := algebraMap ℝ ℂ (weights F 0 i a)
  have hz : (gradRules F).solves w (gridPoint g) := by
    intro i
    rw [gridPoint_pow (box_pos F) g i,
      Finset.sum_coe_sort (gradRules F |>.support i)
        (fun a => w i a * monomialValue (gridPoint g) a),Finset.sum_eq_single 0]
    · simp [w,weights,rhs,monomialValue,coeff_one]
    · intro a _ ha
      simp [w,weights,rhs,coeff_one,ha]
    · simp [gradRules]
  refine ⟨probe _ (gridPoint g),?_,?_⟩
  · rw [pencil_eval,Rules.poly_map,Rules.poly_eigen _ _ _ _ hz,gridValue_eq_eval₂ F g]
    rfl
  · have he : ((algebraMap ℝ ℂ) ∘ startVec F) = Pi.single (origin F) (1:ℂ) := by
      ext i
      simp [startVec,Pi.single_apply,apply_ite]
    rw [he,dotProduct_single_one]
    simp [probe,monomialValue,origin]

theorem pencil_nonsingular (hr : 0 < r) (F : Form r) :
    ((pencil F).map (Polynomial.eval 0)).det ≠ 0 :=
  grid_det_real (box_pos F) hr (pencil_start F)

theorem pencil_cyclic (F : Form r) :
    (krylov ((pencil F).map (Polynomial.eval 0)) (startVec F)).det ≠ 0 :=
  grid_det_krylov_real (box_pos F) (pencil_start F)

end SignBudget.Pencil
