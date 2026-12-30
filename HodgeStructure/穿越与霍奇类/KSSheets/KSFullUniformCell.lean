import KSFullUniformProject

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

open scoped Classical

theorem evalAt (j : J) : proj j (e {j}) = 1 := by
  change KSGerm.mk (KSGerm.const (indicator {j} j)) = 1
  simp [indicator,KSGerm.mk_one]

def inject (j : J) (v : KSGerm.R) : R J := e {j} * diag J v

theorem right (j : J) (v : KSGerm.R) : proj j (inject j v) = v := by
  rw [inject,map_mul,stable,evalAt,one_mul]

theorem left (j : J) (v : R J) : inject j (proj j v) = e {j} * v := by
  obtain ⟨f,h,rfl⟩ := presents v
  let a := constant (indicator {j})
  apply (equal (h:=a.mul (along (h.one j))) (k:=a.mul h)).mpr
  apply Eventually.of_forall
  intro z
  funext i
  by_cases p : i=j
  · subst i
    rfl
  simp [indicator,p]

theorem inter (j : J) (a : R J) (u : KSGerm.R) :
    inject j (proj j a * u) = a * inject j u := by
  rw [inject,map_mul,←mul_assoc]
  have h : e {j} * diag J (proj j a) = e {j} * a := left _ _
  rw [h,inject,mul_comm (e {j}) a,mul_assoc]

def push (j : J) : KSGerm.R →+ R J where
  toFun := inject j
  map_zero' := by rw [inject,map_zero,mul_zero]
  map_add' a b := by rw [inject,map_add,mul_add];rfl

theorem push_multiply (j : J) (a : R J) (u : KSGerm.R) :
    push j (proj j a • u) = a • push j u := inter _ _ _

end
end KSUniform