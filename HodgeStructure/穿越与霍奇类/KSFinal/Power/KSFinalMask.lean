import KSFinalProjector

namespace KSFinal
noncomputable section

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

/-- If only a compressed observation is available, one can evaluate the
    polynomial on its invariant input space without knowing the missing values. -/
theorem filter_mask (R : Subalgebra K (Module.End K X)) (T H : Module.End K X)
    (hh : H*H=H) (ht : H*(T*H)=T*H) (hm : H ∈ R) (hc : T*H ∈ R) (l : List K) :
    filterRun T l * H ∈ R ∧ H * (filterRun T l * H) = filterRun T l * H := by
  induction l with
  | nil =>
    change 1*H ∈ R ∧ H*(1*H)=1*H
    rw [one_mul]
    exact ⟨hm,hh⟩
  | cons b l ih =>
    let G := filterRun T l * H
    have h1 : H*G=G := ih.2
    have hr : filterRun T (b :: l) * H = (T*H-b • H) * G := by
      change (T-b • (1 : Module.End K X)) * filterRun T l * H = _
      rw [mul_assoc]
      change (T-b • (1 : Module.End K X)) * G = _
      rw [sub_mul,smul_mul_assoc,one_mul,sub_mul,mul_assoc,smul_mul_assoc,h1]
    rw [hr]
    exact ⟨R.mul_mem (R.sub_mem hc (R.toSubmodule.smul_mem b hm)) ih.1,by
      rw [← mul_assoc,mul_sub,ht,mul_smul_comm,hh]⟩

theorem recover_mask (R : Subalgebra K (Module.End K X)) (T H P : Module.End K X)
    (hh : H*H=H) (ht : H*(T*H)=T*H) (hp : P*H=P)
    (hm : H ∈ R) (hc : T*H ∈ R) (a : K) (l : List K) (ha : a ∉ l)
    (h : filterRun T l = filterValue a l • P) : P ∈ R := by
  have hmem := R.toSubmodule.smul_mem (filterValue a l)⁻¹
    (filter_mask R T H hh ht hm hc l).1
  rw [h,smul_mul_assoc,hp,inv_smul_smul₀ (filter_ne a l ha)] at hmem
  exact hmem

end
end KSFinal
