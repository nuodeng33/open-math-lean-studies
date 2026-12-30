import KSFinalSCorner

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {X : Type*} [Ring X] [Algebra ℚ X] (A : Subalgebra ℚ X)

/-- The restriction to the selected summand is already a background map. -/
def invisible (D : X) (ha : D∈A) (hd : D*D=D) : Subalgebra ℚ X where
  carrier := {M | D*M=M*D ∧ D*M*D∈A}
  zero_mem' := by simp
  one_mem' := by simp [hd,ha]
  add_mem' := by
    rintro M N ⟨hm,hu⟩ ⟨hn,hv⟩
    change D*(M+N)=(M+N)*D ∧ D*(M+N)*D∈A
    rw [mul_add,add_mul,add_mul]
    exact ⟨by rw [hm,hn],A.add_mem hu hv⟩
  mul_mem' := by
    rintro M N ⟨hm,hu⟩ ⟨hn,hv⟩
    constructor
    · rw [← mul_assoc,hm,mul_assoc,hn,mul_assoc]
    · have hh := A.mul_mem hu hv
      rw [← mul_assoc,← mul_assoc,mul_assoc (D*M) D D,hd,mul_assoc D M D,
        ← hm,← mul_assoc,hd,mul_assoc D M N] at hh
      exact hh
  algebraMap_mem' := by
    intro c
    constructor
    · exact (Algebra.commutes c D).symm
    exact A.mul_mem (A.mul_mem ha (A.algebraMap_mem c)) ha

theorem no_gain (D : X) (ha : D∈A) (hd : D*D=D) (W : Set X)
    (hb : ∀ M∈A, D*M=M*D)
    (hw : ∀ M∈W, D*M=M*D ∧ D*M*D∈A) :
    ∀ M∈circuits A W, D*M=M*D ∧ D*M*D∈A := by
  have h : circuits A W ≤ invisible A D ha hd := by
    apply Algebra.adjoin_le
    rintro M (hm|hm)
    · exact ⟨hb M hm,A.mul_mem (A.mul_mem ha hm) ha⟩
    exact hw _ hm
  exact fun _ hm => h hm

theorem solve_scalar (R P Q : X) (hr : R∈A)
    (he : ∃ a b : ℚ, Q=a • R+b • P) (hq : Q∉A) :
    ∃ T∈A, ∃ c : ℚ, P=T+c • Q := by
  obtain ⟨a,b,rfl⟩ := he
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at hq
    exact hq (A.smul_mem hr a)
  exact ⟨-(b⁻¹ • (a • R)),A.neg_mem (A.smul_mem (A.smul_mem hr a) b⁻¹),b⁻¹,by
    rw [smul_add,inv_smul_smul₀ hb,neg_add_cancel_left]⟩

/-- A non-free restriction yields one literal query whenever the smaller
    summand resolves the larger one and has only two scalar modes. -/
theorem single_of_detected (D R P : X) (hr : R∈A) (hd : D∈sandwich A R)
    (M : X) (he : ∀ a∈A, ∀ b∈A, ∃ u v : ℚ, R*(a*M*b)*R=u • R+v • P)
    (h : D*M*D∉A) : single A {M} P := by
  by_contra hf
  apply h
  refine expand A R M ?_ hd hd
  intro a ha b hb
  by_contra hn
  obtain ⟨T,hT,c,hc⟩ := solve_scalar A R P _ hr (he a ha b hb) hn
  apply hf
  exact ⟨M,Set.mem_singleton _,T,hT,c • (R*a),A.smul_mem (A.mul_mem hr ha) c,
    b*R,A.mul_mem hb hr,by rw [hc];simp only [smul_mul_assoc,mul_assoc]⟩

theorem alternative (D R P : X) (ha : D∈A) (hi : D*D=D) (hr : R∈A)
    (hd : D∈sandwich A R) (W : Set X)
    (hb : ∀ M∈A, D*M=M*D) (hw : ∀ M∈W, D*M=M*D)
    (he : ∀ M∈W, ∀ a∈A, ∀ b∈A, ∃ u v : ℚ, R*(a*M*b)*R=u • R+v • P) :
    single A W P ∨ ∀ M∈circuits A W, D*M=M*D ∧ D*M*D∈A := by
  by_cases h : single A W P
  · exact Or.inl h
  refine Or.inr (no_gain A D ha hi W hb ?_)
  intro M hm
  refine ⟨hw M hm,?_⟩
  by_contra hn
  obtain ⟨Q,hq,hq'⟩ := single_of_detected A D R P hr hd M (he _ hm) hn
  rw [Set.mem_singleton_iff] at hq
  exact h ⟨Q,hq.symm ▸ hm,hq'⟩

end Signal
end
end KSFinal
