import SecondPoleLinkCubicOffsets
import SecondPoleLinkCubicOriginal
import SecondPoleLinkTenLabels

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open TrivSqZeroExt
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {K : Type} [Field K]

theorem cubic_scalar_fst (X Y C G H I : DualNumber K)
    (hy : Y.fst=0) (hh : H.fst=0) :
    (cubicX X Y C G H I).fst=
      15*(2*G.fst-X.fst)*(2*I.fst-C.fst)+X.fst^2*(55*X.fst+120*G.fst)+
      G.fst^2*(105*X.fst-10*G.fst) := by
  simp only [cubicX,fst_add,fst_sub,fst_mul,fst_pow,hy,hh]
  change 15*(2*G.fst-X.fst)*(2*I.fst-C.fst)+X.fst^2*(55*X.fst+120*G.fst)+
    G.fst^2*(105*X.fst-10*G.fst)-24*0^2-72*0*0+16*0^2=_
  ring

theorem cubic_scalar_snd (X Y C G H I n : DualNumber K)
    (hy : Y.fst=0) (hh : H.fst=0) (hn : n.fst=0) :
    (cubicY X Y C G H I n).snd=cubicY X.fst Y.snd C.fst G.fst H.snd I.fst n.snd := by
  unfold cubicY
  simp only [pow_two,snd_add,snd_sub,fst_add,fst_sub,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    fst_mul,
    show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    show (8:DualNumber K).fst=(8:K) from rfl,show (8:DualNumber K).snd=0 from rfl,
    show (10:DualNumber K).fst=(10:K) from rfl,show (10:DualNumber K).snd=0 from rfl,
    show (15:DualNumber K).fst=(15:K) from rfl,show (15:DualNumber K).snd=0 from rfl,
    show (18:DualNumber K).fst=(18:K) from rfl,show (18:DualNumber K).snd=0 from rfl,
    show (24:DualNumber K).fst=(24:K) from rfl,show (24:DualNumber K).snd=0 from rfl,
    show (87:DualNumber K).fst=(87:K) from rfl,show (87:DualNumber K).snd=0 from rfl,
    show (165:DualNumber K).fst=(165:K) from rfl,show (165:DualNumber K).snd=0 from rfl,
    show (198:DualNumber K).fst=(198:K) from rfl,show (198:DualNumber K).snd=0 from rfl,
    show (292:DualNumber K).fst=(292:K) from rfl,show (292:DualNumber K).snd=0 from rfl,
    hy,hh,hn,sub_self,mul_zero,zero_mul,zero_add,add_zero]

theorem cubic_scalar_formula [CharZero K] (a b q y m w t f g X Y C G H I n : DualNumber K)
    (hy : Y.fst=0) (hh : H.fst=0) (hn : n.fst=0) (hw : w.fst=0)
    (h₁ : 8*(3*a-5*f)+(8*q-7*y*m)= -cubicX X Y C G H I)
    (h₂ : 24*(8*(3*b-5*g)+(8*t-7*w*m))= -24*cubicY X Y C G H I n) :
    8*(3*a.fst-5*f.fst)+(8*q.fst-7*y.fst*m.fst)=
      -(15*(2*G.fst-X.fst)*(2*I.fst-C.fst)+X.fst^2*(55*X.fst+120*G.fst)+
      G.fst^2*(105*X.fst-10*G.fst)) ∧
    8*(3*b.snd-5*g.snd)+(8*t.snd-7*w.snd*m.fst)=
      -cubicY X.fst Y.snd C.fst G.fst H.snd I.fst n.snd := by
  constructor
  · have h := congrArg TrivSqZeroExt.fst h₁
    rw [fst_neg,cubic_scalar_fst _ _ _ _ _ _ hy hh] at h
    exact h
  have h := congrArg TrivSqZeroExt.snd h₂
  apply mul_left_cancel₀ (show (24:K)≠0 by norm_num)
  simp only [snd_add,snd_sub,snd_neg,fst_neg,
    show ∀ x y : DualNumber K, (x*y).snd=x.fst*y.snd+x.snd*y.fst from fun _ _ => rfl,
    fst_mul,
    show (3:DualNumber K).fst=(3:K) from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (5:DualNumber K).fst=(5:K) from rfl,show (5:DualNumber K).snd=0 from rfl,
    show (7:DualNumber K).fst=(7:K) from rfl,show (7:DualNumber K).snd=0 from rfl,
    show (8:DualNumber K).fst=(8:K) from rfl,show (8:DualNumber K).snd=0 from rfl,
    show (24:DualNumber K).fst=(24:K) from rfl,show (24:DualNumber K).snd=0 from rfl,
    hw,mul_zero,zero_mul,zero_add,add_zero,cubic_scalar_snd _ _ _ _ _ _ _ hy hh hn] at h
  linear_combination h

#print axioms cubic_scalar_fst
#print axioms cubic_scalar_snd
#print axioms cubic_scalar_formula
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

