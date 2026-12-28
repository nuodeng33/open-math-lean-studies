module

public import PencilTwist.Translation
public import PencilTwist.Upper
public import PencilTwist.Comparisons

@[expose] public section

/-! The actual upper-slot relation in rational mean and difference coordinates. -/
namespace MultiplicationBudget.PencilTwist
open StagesB
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

def potential {R : Type} [CommRing R] (a b A B u i v o c p l j x y : R) :=
  (A+120*q l j)*d c p - 36*q x y +
  (30*a*c+240*a*p-54*a^2+12*b)*q l j +
  12*(a-c)*(l*u-2*j*i) - 12*(l*v-2*j*o) +
  A*(-2*c*a+2*p*a-3*a^2+4*b) + 3*B*(c+a) + 4*q u i

def Incidence {E : Type} [Field E] (z : V E) : Prop :=
  ∃ c p l j x y : E, 6*z 19 =
    potential (z 28) (z 24) (z 27) (z 23) (z 25) (z 26) (z 21) (z 22) c p l j x y

variable {E : Type} [Field E] [CharZero E]

theorem rational_relation (a b A B u i v o c p l j n m z : E)
    (h :
      let a' : Q2 E := ⟨a,0⟩
      let c' : Q2 E := ⟨c,0⟩
      let p' : Q2 E := ⟨p,0⟩
      let l' : Q2 E := ⟨l,j⟩
      let j' : Q2 E := ⟨l,-j⟩
      let u' : Q2 E := ⟨u,i⟩
      let i' : Q2 E := ⟨u,-i⟩
      let N := 3*((⟨n,m⟩ : Q2 E)-(a'-2*p')*l')-u'
      let M := 3*((⟨n,-m⟩ : Q2 E)-(a'-2*p')*j')-i'
      6*(⟨z,0⟩ : Q2 E) =
        ((⟨A,0⟩ : Q2 E)+120*l'*j')*(c'^2-2*c'*p'-2*p'^2) - 4*N*M +
        (30*a'*c'+240*a'*p'-54*a'^2+12*(⟨b,0⟩ : Q2 E))*l'*j' +
        6*(a'-c')*(l'*i'+j'*u') - 6*(l'*(⟨v,-o⟩ : Q2 E)+j'*(⟨v,o⟩ : Q2 E)) +
        (⟨A,0⟩ : Q2 E)*(-2*c'*a'+2*p'*a'-3*a'^2+4*(⟨b,0⟩ : Q2 E)) +
        3*(⟨B,0⟩ : Q2 E)*(c'+a') + 4*u'*i') :
    6*z = potential a b A B u i v o c p l j
      (n-(a-2*p)*l-u/3) (m-(a-2*p)*j-i/3) := by
  have he := congrArg QuadraticAlgebra.re h
  simp only [sq,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,zero_mul,mul_zero,zero_add,
    add_zero,sub_zero] at he
  rw [he]
  unfold potential q d
  ring

theorem incidence_centered (z : V E) : Incidence (translate (twisted z) (8:E)⁻¹) := by
  let u := twisted z
  let s := -(u 29 * (8:E)⁻¹)
  let t := -(u 30 * (8:E)⁻¹)
  let x := move (pair srcSwap z) (⟨s,t⟩ : Q2 E) ⟨s,-t⟩
  let w := centeredTarget u
  have hx : H x = pair dstSwap w := by
    rw [show x = move _ _ _ from rfl,translation,←pair_twisted]
    exact (pair_shifted u s t).symm
  have hh : H x 29 = 0 ∧ H x 30 = 0 := by
    rw [hx]
    change (⟨w 29,w 30⟩ : Q2 E) = 0 ∧ (⟨w 29,-w 30⟩ : Q2 E) = 0
    rw [show w 29 = 0 from (centered_heads u).1,show w 30 = 0 from (centered_heads u).2,neg_zero]
    exact ⟨rfl,rfl⟩
  have high := actual_mixed_quartic x hh.1 hh.2
  rw [hx] at high
  let l := z 15 + s*3
  let j := z 23 + t*3
  let n := z 16 + s*(2*z 4)
  let m := z 24 + t*(2*z 4)
  have h15 : x 15 = ⟨l,j⟩ := by
    change (⟨z 15,z 23⟩ : Q2 E) + (⟨s,t⟩ : Q2 E)*3 = _
    ext <;> simp [l,j,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  have h23 : x 23 = ⟨l,-j⟩ := by
    change (⟨z 15,-z 23⟩ : Q2 E) + (⟨s,-t⟩ : Q2 E)*3 = _
    ext <;> simp [l,j,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    exact add_comm _ _
  have h16 : x 16 = ⟨n,m⟩ := by
    change (⟨z 16,z 24⟩ : Q2 E) + (⟨s,t⟩ : Q2 E)*(2*⟨z 4,0⟩) = _
    ext <;> simp [n,m,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  have h24 : x 24 = ⟨n,-m⟩ := by
    change (⟨z 16,-z 24⟩ : Q2 E) + (⟨s,-t⟩ : Q2 E)*(2*⟨z 4,0⟩) = _
    ext <;> simp [n,m,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
    exact add_comm _ _
  dsimp only at high
  rw [h15,h23,h16,h24] at high
  have h := rational_relation (w 28) (w 24) (w 27) (w 23) (w 25) (w 26)
    (w 21) (w 22) (z 1) (z 4) l j n m (w 19) high
  exact ⟨z 1,z 4,l,j,_,_,h⟩

#print axioms rational_relation
#print axioms incidence_centered
end
end MultiplicationBudget.PencilTwist
