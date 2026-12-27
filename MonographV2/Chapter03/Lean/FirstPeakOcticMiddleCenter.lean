import FirstPeakOcticMiddleProjectQ
import FirstPeakOcticMiddleProjectP

/-! Uniform zero-ratio exclusion and exact recovery of the only possible center on the other chart. The column coefficients are allowed to vanish at this step. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]
namespace Middle

variable {p q P Q a b f s r n e : K}

theorem zero_ratio (lo : Low 1 0 P Q a b f s r n e)
    (hi : High 0 P Q a b f s r n e) (active : Axes a f s b 1 r n P Q) : False := by
  obtain ⟨_,hb,hs,ha,he,hn,hf⟩ := reduce lo
  have f0 : f=P/4 := by
    unfold D M S at hf
    linear_combination 2*hf
  have h : H a b n=0 := by
    rw [ha,hb,hn,f0]
    unfold H N E A T S B
    ring
  have ev : e=7*P/512+3*Q/8 := by
    rw [he,f0]
    unfold E A T S B
    ring
  have t : T b P Q= -135*P/1024-3*Q/16 := by rw [hb,T,B];ring
  have z : e= -6*T b P Q ∨ e=0 := by
    have k := hi.1
    rw [h] at k
    have m : (e- -6*T b P Q)*e=0 := by linear_combination -k
    rcases mul_eq_zero.mp m with l|l
    · exact .inl (sub_eq_zero.mp l)
    exact .inr l
  rw [ev,t] at z
  obtain ⟨zp,zq⟩ : P=0 ∧ Q=0 := by
    rcases mul_eq_zero.mp active.separated with z0|z0
    · refine ⟨z0,?_⟩
      rw [z0] at z
      rcases z with l|l
      · linear_combination -4*l/3
      linear_combination 8*l/3
    refine ⟨?_,z0⟩
    rw [z0] at z
    rcases z with l|l
    · linear_combination -256*l/199
    linear_combination 512*l/7
  subst P Q
  exact no_free lo (by norm_num [D]) active

theorem center (lo : Low p 1 0 1 a b f s r n e)
    (hi : High 1 0 1 a b f s r n e) :
    p= -4/3 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧ r=1/2 ∧ n=4/3 ∧ e=0 := by
  have z := ColumnQ.project lo hi
  obtain ⟨hr,hb,hs,ha,he,hn,hf⟩ := reduce lo
  have f0 : f=0 := by
    rw [z] at hf
    norm_num [M,D,E,A,S,B,T] at hf
    exact hf
  refine ⟨z,?_,?_,f0,?_,hr,?_,?_⟩ <;>
    norm_num [z,ha,hb,hs,hn,he,N,E,A,S,B,T,f0]

theorem move_low (h : Low p q P Q a b f s r n e) (z : K) :
    Low p q (z*P) (z*Q) (z*a) b (z*f) (z*s) r (z*n) (z*e) := by
  obtain ⟨c4,c5,c6,c7,c8,c9,c10⟩ := h
  refine ⟨?_,?_,c6,?_,?_,c9,?_⟩
  · linear_combination z*c4
  · linear_combination z*c5
  · unfold T at c7 ⊢
    linear_combination z*c7
  · linear_combination z*c8
  unfold T at c10 ⊢
  linear_combination z*c10

theorem move_high (h : High q P Q a b f s r n e) (z : K) :
    High q (z*P) (z*Q) (z*a) b (z*f) (z*s) r (z*n) (z*e) := by
  obtain ⟨k,j⟩ := h
  constructor
  · unfold T H at k ⊢
    linear_combination z^2*k
  intro e1
  rcases j e1 with ⟨a,b⟩|v
  · left
    constructor
    · unfold H at a ⊢
      linear_combination z*a
    unfold T at b ⊢
    linear_combination z*b
  right
  unfold Minor H at v ⊢
  linear_combination z^4*v

theorem unique (lo : Low p q P Q a b f s r n e)
    (hi : High q P Q a b f s r n e) (active : Axes a f s b 1 r n P Q)
    (domain : (p=1 ∧ q=0) ∨ q=1) (nz : D p q≠0) :
    q=1 ∧ p= -4/3 ∧ P=0 ∧ Q≠0 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧
      r=1/2 ∧ n=4*Q/3 ∧ e=0 := by
  rcases domain with ⟨rfl,rfl⟩|rfl
  · exact False.elim (zero_ratio lo hi active)
  by_cases z : P=0
  · subst P
    have k : Q≠0 := by intro t;subst Q;exact no_free lo nz active
    have h := move_low lo Q⁻¹
    have d := move_high hi Q⁻¹
    rw [mul_zero,inv_mul_cancel₀ k] at h d
    obtain ⟨w,sa,sb,sf,ss,sr,sn,se⟩ := center h d
    have clean {x : K} (u : Q⁻¹*x=0) := (mul_eq_zero.mp u).resolve_left (inv_ne_zero k)
    refine ⟨rfl,w,rfl,k,clean sa,sb,clean sf,clean ss,sr,?_,clean se⟩
    have u := congrArg (Q*·) sn
    rw [←mul_assoc,mul_inv_cancel₀ k,one_mul] at u
    linear_combination u
  have k := (mul_eq_zero.mp active.separated).resolve_left z
  subst Q
  have h := move_low lo P⁻¹
  have d := move_high hi P⁻¹
  rw [mul_zero,inv_mul_cancel₀ z] at h d
  exact False.elim (ColumnP.project h d)

#print axioms zero_ratio
#print axioms center
#print axioms move_low
#print axioms move_high
#print axioms unique
end Middle
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
