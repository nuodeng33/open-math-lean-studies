import SixthBranchNormalize

/-! Sign of the auxiliary seventh coefficient. Each odd row vanishes
on the divisor o=0. The identities follow directly from dilation by −1,
with no expansion or truncation of the two division remainders. -/
namespace MF25.ReflectionSixthPacket.Source
open Polynomial MultiplicationBudget MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
open _root_.MF25.ReflectionSixthPacket.Dilation Lift
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
variable {E : Type} [Field E]

def evenSlot (i : Fin 11) := i.val=5 ∨ i.val=8

def sign (i : Fin 11) : E := if i.val=5 ∨ i.val=8 then 1 else -1

theorem sign_vector {d : Division E} (h : Good d) (e : E) (i : Fin 11) :
    (stretch (-1) d).vector e i=sign i*d.vector e i := by
  have n : (-1:E)≠0 := neg_ne_zero.mpr one_ne_zero
  let q := stretch (-1) d
  have H : q.H= -d.H := by
    have a := fifth n h.y h.t
    norm_num at a
    exact a
  have J : q.J= -d.J := by
    have a := J_scale n h
    norm_num at a
    exact a
  have N : q.N= -d.N := by
    have a := N_scale n h
    norm_num at a
    exact a
  have k : q.k=d.k := by
    change (stretch (-1) d).W.coeff 2=_
    rw [w_scale n h,exact_slot n 4 2 (by decide)]
    norm_num [Division.k]
  have l : q.l= -d.l := by
    change (stretch (-1) d).W.coeff 1=_
    rw [w_scale n h,exact_slot n 4 1 (by decide)]
    norm_num [Division.l]
  have A : q.A=d.A := by
    change (stretch (-1) d).V.coeff 6=_
    rw [v_scale n h,exact_slot n 8 6 (by decide)]
    norm_num [Division.A]
  have B : q.B= -d.B := by
    change (stretch (-1) d).V.coeff 5=_
    rw [v_scale n h,exact_slot n 8 5 (by decide)]
    norm_num [Division.B]
  have v₄ : q.V.coeff 4=d.V.coeff 4 := by
    change (stretch (-1) d).V.coeff 4=_
    rw [v_scale n h,exact_slot n 8 4 (by decide)]
    norm_num
  have F : q.F=d.F := by change (-1:E)^6*d.F=_;norm_num
  have G : q.G= -d.G := by change (-1:E)^7*d.G=_;norm_num
  have P : q.P= -d.P := by change (-1:E)^9*d.P=_;norm_num
  have r₃ : q.rev e 3= -d.rev e 3 := by
    have a := reversed n h e 3 (by decide)
    norm_num at a
    exact a
  have r₅ : q.rev e 5= -d.rev e 5 := by
    have a := reversed n h e 5 (by decide)
    norm_num at a
    exact a
  have r₆ : q.rev e 6=d.rev e 6 := by
    have a := reversed n h e 6 (by decide)
    norm_num at a
    exact a
  have p11 : q.projected 11= -d.projected 11 := by
    have a := projected n h 11 (by decide)
    norm_num at a
    exact a
  have p10 : q.projected 10=d.projected 10 := by
    have a := projected n h 10 (by decide)
    norm_num at a
    exact a
  have p9 : q.projected 9= -d.projected 9 := by
    have a := projected n h 9 (by decide)
    norm_num at a
    exact a
  have p7 : q.projected 7= -d.projected 7 := by
    have a := projected n h 7 (by decide)
    norm_num at a
    exact a
  have p6 : q.projected 6=d.projected 6 := by
    have a := projected n h 6 (by decide)
    norm_num at a
    exact a
  have p5 : q.projected 5= -d.projected 5 := by
    have a := projected n h 5 (by decide)
    norm_num at a
    exact a
  have p3 : q.projected 3= -d.projected 3 := by
    have a := projected n h 3 (by decide)
    norm_num at a
    exact a
  have p9' : q.ninth= -d.ninth := by
    rw [Division.ninth,p9,A,p11,Division.ninth]
    ring
  have p7' : q.seventh= -d.seventh := by
    rw [Division.seventh,p7,A,p9',B,p10,v₄,p11,Division.seventh]
    ring
  change q.vector e i=_
  fin_cases i <;> norm_num [Division.vector,sign,H,J,N,F,G,P,k,l,r₃,r₅,r₆,p11,p10,p9',p7',p6,p5,p3]
  all_goals ring

theorem flip_labels (m : AffineB.Labels E) (Z o w : E) :
    scale (-1) 32 (NormalB.target (weights m Z o w))=NormalB.target (weights m Z (-o) w) := by
  have n : (-1:E)≠0 := neg_ne_zero.mpr one_ne_zero
  have e : ∀ i : Fin 31,
      (scale (-1) 32 (NormalB.target (weights m Z o w))).coeff i.val=weights m Z (-o) w i := by
    intro i
    rw [exact_slot n 32 i.val (by omega),coefficients]
    unfold weights
    by_cases ei : i.val%2=0
    · rw [ite_eq_left ei,ite_eq_left ei,show 32-i.val=2*((32-i.val)/2) by omega,pow_mul]
      simp
    · rw [ite_eq_right ei,ite_eq_right ei,show 32-i.val=1+2*((31-i.val)/2) by omega,pow_add,pow_mul]
      simp
  rw [←NormalB.centered_series (centered n (NormalB.target_top (weights m Z o w)) (by decide))]
  exact congrArg NormalB.target (funext e)

theorem flip_inputs (x : Column E) (o : E) : scaledInputs (-1) (blanks x o)=blanks x (-o) := by
  norm_num [scaledInputs,blanks]

variable [CharZero E]

theorem sign_equations {Y : E[X]} (hy : Centered Y 32) (w : RowInput E) (e P : E) (i : Fin 11) :
    equations (scale (-1) 32 Y) (scaledInputs (-1) w) e (-P) i=sign i*equations Y w e P i := by
  have n : (-1:E)≠0 := neg_ne_zero.mpr one_ne_zero
  let d := input Y (prefixT Y w P) w P
  have h : Good d := ⟨hy,prefix_top Y w P⟩
  have p : -P=(-1:E)^9*P := by norm_num
  rw [p,equations,section_prefix n hy]
  exact sign_vector h e i

theorem sign_core (m : AffineB.Labels E) (Z : E) (x : Column E) (o : E) (i : Fin 11) :
    core m Z x (-o) i=sign i*core m Z x o i := by
  have e := sign_equations (NormalB.target_top (weights m Z o (x 10)))
    (blanks x o) (x 5) (o*x 7) i
  rw [flip_labels,flip_inputs,←neg_mul] at e
  exact e

theorem odd_zero (m : AffineB.Labels E) (Z : E) (x : Column E) (i : Fin 11)
    (h : ¬ evenSlot i) : core m Z x 0 i=0 := by
  have e := sign_core m Z x 0 i
  unfold evenSlot at h
  rw [neg_zero,sign,ite_eq_right h,neg_one_mul] at e
  linear_combination e/2

#print axioms sign_vector
#print axioms flip_labels
#print axioms sign_core
#print axioms odd_zero
end
end MF25.ReflectionSixthPacket.Source
