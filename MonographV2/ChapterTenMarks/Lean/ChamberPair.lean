import ChamberInt
namespace Perturbed.Chamber
open Perturbed.Interval Perturbed.Five
def z2 (a b:Fin 35) (i j:Fin 3) : ZBall := ((zr a i).mul (zr b j)).sub ((zr a j).mul (zr b i))
def pass2 (a b:Fin 35) : Bool :=
  (List.finRange 3).any (fun i => (List.finRange 3).any (fun j => (z2 a b i j).r < |(z2 a b i j).c|))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem cert_pairs (a b:Fin 35) : a<b → pass2 a b := by
  fin_cases a <;> revert b <;> decide +kernel
theorem norm_pair (f:Fin 7→ℝ) (hf:∀ i,(rootBox i).holds (f i)) (a b:Fin 35) (hlt:a<b) :
    LinearIndependent ℝ ![normal f a,normal f b] := by
  have hp:=cert_pairs a b hlt
  unfold pass2 at hp
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hp
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  have hk : (z2 a b i j).box.holds (normal f a i*normal f b j-normal f a j*normal f b i) := by
    unfold z2
    rw [ZBall.bs,ZBall.bm,ZBall.bm]
    exact Ball.sub_ok (Ball.mul_ok (normal_ok _ hf _ _) (normal_ok _ hf _ _))
      (Ball.mul_ok (normal_ok _ hf _ _) (normal_ok _ hf _ _))
  have hd := ZBall.excludes_zero hk (of_decide_eq_true hj)
  rw [LinearIndependent.pair_iff]
  intro s t h
  have x:=congrFun h i
  have y:=congrFun h j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at x y
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination normal f b j * x - normal f b i * y
  · apply (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination normal f a i * y - normal f a j * x
end Perturbed.Chamber
