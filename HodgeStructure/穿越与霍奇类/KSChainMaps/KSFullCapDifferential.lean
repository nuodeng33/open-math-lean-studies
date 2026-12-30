import KSFullCapLower

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)
variable {p u : ℕ} {F : Word → M →+ N}

def derive (u : ℕ) (F : Word → M →+ N) (s : Word) : M →+ N :=
  B.d.comp (F s) - neg u • (F s).comp A.d

theorem focus (h : order p F) (u : ℕ) : order p (derive A B u F) := by
  intro s t e
  rw [derive,derive,h s t e]

theorem signTwice (p u : ℕ) : neg (u+p) * neg p = neg u := by
  rw [KSDg.sum,mul_assoc,KSDg.square,mul_one]

theorem verticalAt (h : order p F) (u n : ℕ) (s : Word) (x : M) :
    over B.d (cap A p F (atom n s x)) -
      neg (u+p) • cap A p F (over A.d (atom n s x)) =
      cap A p (derive A B u F) (atom n s x) := by
  rw [overAt,evaluate A h,evaluate A h,evaluate A (focus A B h u)]
  by_cases k : p ≤ n
  · simp only [ite_eq_left k,map_zsmul,overAt,gradeD,derive,AddMonoidHom.sub_apply,
      AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,map_sub,smul_sub]
    rw [smul_comm (neg (u+p)) (coefficient p),smul_smul (neg (u+p)),signTwice]
  simp [k]

theorem vertical (h : order p F) (u : ℕ) :
    (over B.d).comp (cap A p F) - neg (u+p) • (cap A p F).comp (over A.d) =
      cap A p (derive A B u F) :=
  determine (fun n s x => verticalAt A B h u n s x)

theorem chain (h : order p F) (t : homogeneous A B u F) :
    B.D.comp (cap A p F) - neg (u+p) • (cap A p F).comp A.D =
      cap A p (derive A B u F) + neg u • cap A (p+1) (delta p F) := by
  rw [←vertical A B h,←faces A B h t]
  apply AddMonoidHom.ext
  intro x
  change (over B.d (cap A p F x) + horizontal B (cap A p F x)) -
    neg (u+p) • (cap A p F (over A.d x + horizontal A x)) = _
  simp only [AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,
    AddMonoidHom.comp_apply,map_add,smul_add]
  abel

end
end KSCap