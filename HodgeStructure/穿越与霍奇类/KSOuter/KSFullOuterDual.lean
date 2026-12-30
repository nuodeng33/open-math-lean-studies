import KSFullSigmaFull

namespace KSOuter
open KSSeed
open scoped Matrix
noncomputable section

def dualMatrix (A : R2) : R2 := !![A 1 1,-A 1 0;-A 0 1,A 0 0]
def dress (b : Bool) (A : R2) : R2 := if b then dualMatrix A else A

theorem dressProd (b : Bool) (A B : R2) : dress b (A*B) = dress b A*dress b B := by
  cases b
  · rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dress,dualMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem dressTwice (b : Bool) (A : R2) : dress b (dress b A) = A := by
  cases b
  · rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dress,dualMatrix]

theorem dressScalar (b : Bool) (z : ℂ) : dress b (z • (1:R2)) = z • (1:R2) := by
  cases b
  · rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dress,dualMatrix]

theorem dressOne (b : Bool) : dress b (1:R2) = 1 := by simpa using dressScalar b 1

theorem isDual (L : LatticeMap) (a : Period) (x : Pair) :
    dress true (L.twist a x) = (L.twist a x)⁻¹ᵀ := by
  rw [Matrix.inv_def,L.detOne,Ring.inverse_eq_inv,inv_one,one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dress,dualMatrix,Matrix.adjugate_fin_two]

def block (L : LatticeMap) (b : Bool) (a : Period) (x : Pair) := dress b (L.twist a x)

theorem blockLaw (L : LatticeMap) (b : Bool) (a c : Period) (x : Pair) :
    block L b (a+c) x = block L b a (x+displacement c) * block L b c x := by
  rw [block,block,block,L.twistLaw,dressProd]

theorem blockZero (L : LatticeMap) (b : Bool) (x : Pair) : block L b 0 x = 1 := by
  rw [block,L.twistZero,dressOne]

theorem blockAnalytic (L : LatticeMap) (b : Bool) (a : Period) (i j : Fin 2) :
    Differentiable ℂ (fun x => block L b a x i j) := by
  have p (r s : Fin 2) : Differentiable ℂ (fun x => L.twist a x r s) := by
    have k := contDiff_pi.mp ((L.twistAnalytic a).clm_apply (contDiff_const (c:=Pi.single s (1:ℂ)))) r
    simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply] using k.differentiable (by simp)
  cases b
  · exact p _ _
  fin_cases i <;> fin_cases j <;> simp [block,dress,dualMatrix]
  · exact p _ _
  · exact p _ _
  · exact p _ _
  exact p _ _

theorem finiteSimple (L : LatticeMap) (b : Bool) {n : ℕ} (hn : 0<n)
    (f : Pair → R2) (hf : ∀ i j, Differentiable ℂ (fun z => f z i j))
    (hw : ∀ a x, f (x+displacement (n • a))*block L b (n • a) x =
                  block L b (n • a) x*f x) :
    ∃ c : ℂ, ∀ x, f x = c • (1:R2) := by
  let G := fun x => dress b (f ((n:ℂ) • x))
  have hG : ∀ i j, Differentiable ℂ (fun z => G z i j) := by
    have p (i j) : Differentiable ℂ (fun x : Pair => f ((n:ℂ) • x) i j) :=
      (hf i j).comp (KSDegree.dilation n hn).differentiable
    intro i j
    dsimp only [G]
    cases b
    · exact p i j
    fin_cases i <;> fin_cases j <;> simp [dress,dualMatrix]
    · exact p _ _
    · exact p _ _
    · exact p _ _
    exact p _ _
  let M := KSDegree.join (doubled L) (KSDegree.times n hn)
  have he : M.bundleEnd G := by
    refine ⟨hG,?_⟩
    intro a x
    have h := congrArg (dress b) (hw a ((n:ℂ) • x))
    rw [block,dressProd,dressProd,dressTwice,LatticeMap.twist,
        mul_smul_comm,smul_mul_assoc] at h
    have t := smul_right_injective _ (pow_ne_zero 2
      (inv_ne_zero (L.diagUnit (n • a) ((n:ℂ) • x)))) h
    rw [KSDegree.repeatPeriod,←smul_add] at t
    exact t
  obtain ⟨c,hc⟩ := M.simple he
  refine ⟨c,fun x => ?_⟩
  have e := congrArg (dress b) (hc ((n:ℂ)⁻¹ • x))
  unfold G at e
  rw [dressTwice,dressScalar,smul_inv_smul₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')] at e
  exact e

end
end KSOuter