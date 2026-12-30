import KSFinalResponse

namespace KSFinal
noncomputable section

variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]

namespace Forms

abbrev Square (K N : Type*) := Matrix N N K
abbrev Fourth (K N : Type*) := N → N → N → N → K


def halfWedge (P : Square K N) : Fourth K N :=
  fun a b c d => P a b * P c d - P a c * P b d + P a d * P b c

def contraction (Ω : Fourth K N) : Module.End K (Square K N) where
  toFun Y := Matrix.of fun a b => ∑ c, ∑ d, Ω a b c d * Y c d
  map_add' X Y := by
    ext a b
    simp only [Matrix.of_apply,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r Y := by
    ext a b
    simp only [Matrix.of_apply,Matrix.smul_apply,mul_smul_comm, Finset.smul_sum,RingHom.id_apply]

omit [Fintype N] [DecidableEq N] in
theorem flip {P : Square K N} (hp : P.transpose = -P) (a b : N) : P a b = -(P b a) :=
  congrArg (fun x : Square K N => x b a) hp

omit [DecidableEq N] in
theorem by_trace (P Y : Square K N) (hy : Y.transpose = -Y) :
    (∑ c, ∑ d, P c d * Y c d) = -(P * Y).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [flip hy c d,mul_neg]

omit [DecidableEq N] in
theorem side (P Y : Square K N) (hp : P.transpose = -P) (a b : N) :
    (∑ c, ∑ d, P a c * P b d * Y c d) = -((P*Y*P) a b) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  rw [flip hp b d]
  ring

omit [DecidableEq N] in
theorem side' (P Y : Square K N) (hp : P.transpose = -P) (hy : Y.transpose = -Y) (a b : N) :
    (∑ c, ∑ d, P a d * P b c * Y c d) = (P*Y*P) a b := by
  rw [Finset.sum_comm, ← neg_neg ((P*Y*P) a b), ← side P Y hp a b]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [flip hy d c,mul_neg]

omit [DecidableEq N] in
theorem halfWedge_contract (P Y : Square K N) (hp : P.transpose = -P) (hy : Y.transpose = -Y) :
    contraction (halfWedge P) Y =
      (-(P*Y).trace) • P + ((P*Y*P) + (P*Y*P)) := by
  ext a b
  simp only [contraction,halfWedge,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,side P Y hp,side' P Y hp hy]
  have he : (∑ c, ∑ d, P a b * P c d * Y c d) = P a b * (-(P*Y).trace) := by
    rw [← by_trace P Y hy]
    simp only [Finset.mul_sum,mul_assoc]
  rw [he,smul_eq_mul]
  ring

end Forms
end
end KSFinal
