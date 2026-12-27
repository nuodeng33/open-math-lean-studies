import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! No direction on the small-constant face of the quartic pole. The odd triple is projective, the auxiliary columns may both vanish, and the half-difference may have a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

def H (a b n : K) := 120*a*b+n
def T (b P Q : K) := 20*b^3*P+b*Q

structure Axes (a f s b g r n P Q : K) : Prop where
  odd : b≠0 ∨ g≠0 ∨ r≠0
  other : a≠0 ∨ f≠0 ∨ s≠0 ∨ n≠0 ∨ P≠0 ∨ Q≠0
  separated : P*Q=0

def Head (a f b g n η P Q : K) : Prop :=
  (∃ x : K, η=x*H a b n ∧
    -H a b n*(x^2+6*x+6)/6+2*f*g/3-(x+2)*T b P Q=0) ∨
  (H a b n=0 ∧ η= -6*T b P Q)

theorem columns {b P Q : K} (hb : b≠0) (sep : P*Q=0) (hit : T b P Q=0) :
    P=0 ∧ Q=0 := by
  unfold T at hit
  rcases mul_eq_zero.mp sep with p|q
  · rw [p,mul_zero,zero_add] at hit
    exact ⟨p,(mul_eq_zero.mp hit).resolve_left hb⟩
  rw [q,mul_zero,add_zero] at hit
  exact ⟨(mul_eq_zero.mp hit).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)),q⟩

theorem small_columns {η b P Q : K} (hb : b≠0) (sep : P*Q=0)
    (e : η/2+28*b^3*P/27+b*Q=0) (h : η=0 ∨ η= -6*T b P Q) :
    P=0 ∧ Q=0 := by
  rcases mul_eq_zero.mp sep with p|q
  · refine ⟨p,?_⟩
    apply mul_left_cancel₀ hb
    unfold T at h
    rw [p] at e h
    rcases h with h|h
    · linear_combination e-h/2
    linear_combination h/4-e/2
  refine ⟨?_,q⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hb)
  unfold T at h
  rw [q] at e h
  rcases h with h|h
  · linear_combination 27*(e-h/2)/28
  linear_combination -27*(e-h/2)/1592

theorem small {a b f g s r d n P Q η : K}
    (active : Axes a f s b g r n P Q)
    (early : Head a f b g n η P Q)
    (row4 : 2*s*r=0)
    (row5 : -f+2*d*s+r^2*P=0)
    (row6 : -g+2*d*r=0)
    (row7 : η/2+H a b n-6*a*g-4*a*d*r-6*b*f-4*b*d*s+T b P Q-
      2*b*r^2*P-2*f*r-2*g*s-4*s*r=0)
    (row8 : -8*a-3*s=0)
    (row9 : -8*b-3*r=0)
    (row10 : -8*a*b-9*a*r-9*b*s-4*s*r+n/3=0) : False := by
  have rb : r= -8*b/3 := by linear_combination -row9/3
  have hb : b≠0 := by
    intro z
    have zr : r=0 := by rw [rb,z,mul_zero,zero_div]
    have zg : g=0 := by rw [zr] at row6;linear_combination -row6
    have d0 := active.odd
    simp [z,zr,zg] at d0
  have nr : r≠0 := by rw [rb];exact div_ne_zero (mul_ne_zero (by norm_num) hb) (by norm_num)
  have zs := (mul_eq_zero.mp ((mul_eq_zero.mp row4).resolve_right nr)).resolve_left (by norm_num)
  have za : a=0 := by rw [zs] at row8;linear_combination -row8/8
  have zn : n=0 := by rw [za,zs] at row10;linear_combination 3*row10
  have hh : H a b n=0 := by simp [H,za,zn]
  have hf : f=64*b^2*P/9 := by rw [zs,rb] at row5;linear_combination -row5
  have cut : η=0 ∨ η= -6*T b P Q := by
    rcases early with ⟨x,hx,_⟩|⟨_,he⟩
    · exact .inl (by rw [hx,hh,mul_zero])
    exact .inr he
  have z : η/2+28*b^3*P/27+b*Q=0 := by
    rw [hh,za,zs,hf,rb,T] at row7
    linear_combination row7
  obtain ⟨zp,zq⟩ := small_columns hb active.separated z cut
  have ho := active.other
  simp [za,hf,zs,zn,zp,zq] at ho

#print axioms columns
#print axioms small_columns
#print axioms small
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
