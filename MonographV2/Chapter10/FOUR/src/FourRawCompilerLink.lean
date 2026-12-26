import FourRawVector
open Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2000000

private theorem step_wire' (c : ℕ→ℕ→ℝ) (x : ℝ) (j : ℕ) (y : ℝ)
    (he : line j (wire x c j) (c (2*j))*line j (wire x c j) (c (2*j+1))=y) :
    wire x c (j+1)=fun i => if i=j+2 then y else wire x c j i := by
  funext i
  rw [wire,he]

theorem rawSlot0_0 (a : Flat) : slots 4 (rawVector a) 0 0 = a.val 1 := rfl
theorem rawSlot0_1 (a : Flat) : slots 4 (rawVector a) 0 1 = 1 := rfl
theorem rawSlot1_0 (a : Flat) : slots 4 (rawVector a) 1 0 = a.val 2 := rfl
theorem rawSlot1_1 (a : Flat) : slots 4 (rawVector a) 1 1 = 1 := rfl
theorem rawSlot2_0 (a : Flat) : slots 4 (rawVector a) 2 0 = a.val 5 := rfl
theorem rawSlot2_1 (a : Flat) : slots 4 (rawVector a) 2 1 = a.val 3 := rfl
theorem rawSlot2_2 (a : Flat) : slots 4 (rawVector a) 2 2 = 1 := rfl
theorem rawSlot3_0 (a : Flat) : slots 4 (rawVector a) 3 0 = a.val 6 := rfl
theorem rawSlot3_1 (a : Flat) : slots 4 (rawVector a) 3 1 = a.val 4 := rfl
theorem rawSlot3_2 (a : Flat) : slots 4 (rawVector a) 3 2 = 1 := rfl
theorem rawSlot4_0 (a : Flat) : slots 4 (rawVector a) 4 0 = a.val 7 := rfl
theorem rawSlot4_1 (a : Flat) : slots 4 (rawVector a) 4 1 = a.val 8 := rfl
theorem rawSlot4_2 (a : Flat) : slots 4 (rawVector a) 4 2 = a.val 9 := rfl
theorem rawSlot4_3 (a : Flat) : slots 4 (rawVector a) 4 3 = 1 := rfl
theorem rawSlot5_0 (a : Flat) : slots 4 (rawVector a) 5 0 = a.val 10 := rfl
theorem rawSlot5_1 (a : Flat) : slots 4 (rawVector a) 5 1 = a.val 11 := rfl
theorem rawSlot5_2 (a : Flat) : slots 4 (rawVector a) 5 2 = a.val 12 := rfl
theorem rawSlot5_3 (a : Flat) : slots 4 (rawVector a) 5 3 = 1 := rfl
theorem rawSlot6_0 (a : Flat) : slots 4 (rawVector a) 6 0 = a.val 13 := rfl
theorem rawSlot6_1 (a : Flat) : slots 4 (rawVector a) 6 1 = a.val 14 := rfl
theorem rawSlot6_2 (a : Flat) : slots 4 (rawVector a) 6 2 = a.val 15 := rfl
theorem rawSlot6_3 (a : Flat) : slots 4 (rawVector a) 6 3 = a.val 16 := rfl
theorem rawSlot6_4 (a : Flat) : slots 4 (rawVector a) 6 4 = 1 := rfl
theorem rawSlot7_0 (a : Flat) : slots 4 (rawVector a) 7 0 = a.val 17 := rfl
theorem rawSlot7_1 (a : Flat) : slots 4 (rawVector a) 7 1 = a.val 18 := rfl
theorem rawSlot7_2 (a : Flat) : slots 4 (rawVector a) 7 2 = a.val 19 := rfl
theorem rawSlot7_3 (a : Flat) : slots 4 (rawVector a) 7 3 = a.val 20 := rfl
theorem rawSlot7_4 (a : Flat) : slots 4 (rawVector a) 7 4 = 1 := rfl
theorem rawSlot8_0 (a : Flat) : slots 4 (rawVector a) 8 0 = a.val 22 := rfl
theorem rawSlot8_1 (a : Flat) : slots 4 (rawVector a) 8 1 = a.val 23 := rfl
theorem rawSlot8_2 (a : Flat) : slots 4 (rawVector a) 8 2 = a.val 24 := rfl
theorem rawSlot8_3 (a : Flat) : slots 4 (rawVector a) 8 3 = a.val 25 := rfl
theorem rawSlot8_4 (a : Flat) : slots 4 (rawVector a) 8 4 = a.val 21 := rfl
theorem rawSlot8_5 (a : Flat) : slots 4 (rawVector a) 8 5 = a.val 0 := rfl

theorem compiler_flat_output (a : Flat) :
    rawPoly 4 (rawVector a) = C (a.val 0)*monoLowerOutput (flatForward a).2.2 := by
  apply Polynomial.funext
  intro x
  unfold rawPoly
  change evalRingHom x _ = _
  rw [readout_map]
  have hw : (fun j i => evalRingHom x (weights (slots 4 (rawVector a)) j i)) = slots 4 (rawVector a) := by
    funext j i; exact eval_C
  rw [hw,show evalRingHom x X=x from eval_X]
  let c := slots 4 (rawVector a)
  change readout x c 4 = _
  let r := (flatForward a).2.2
  let y := (firstRegister r.1).eval x
  let z := (secondLeft r.1*secondRight r.1).eval x
  let l := r.2.1
  let h := r.2.2.1
  let u := (z+l 2*y+l 1*x+l 0)*(z+h 2*y+h 1*x+h 0)
  let lower (q : Free4) := q 0+q 1*x+q 2*y+q 3*z
  let v := (u+lower r.2.2.2.1)*(u+lower r.2.2.2.2.1)
  have h0 : wire x c 0 = fun i => if i=0 then 1 else x := rfl
  have h1 := step_wire' c x 0 y (by
    simp only [line,Finset.sum_range_succ,h0]
    rw [show y=(x+a.val 1)*(x+a.val 2) by simp [y,r,flatForward,firstRegister]]
    simp [c,rawSlot0_0,rawSlot0_1,rawSlot1_0,rawSlot1_1]
    ring)
  have h2 := step_wire' c x 1 z (by
    simp only [line,Finset.sum_range_succ,h1,h0]
    rw [show z=(y+a.val 3*x+a.val 5)*(y+a.val 4*x+a.val 6) by simp [z,y,r,flatForward,secondLeft,secondRight]]
    simp [c,rawSlot2_0,rawSlot2_1,rawSlot2_2,rawSlot3_0,rawSlot3_1,rawSlot3_2]
    ring)
  have h3 := step_wire' c x 2 u (by
    simp only [line,Finset.sum_range_succ,h2,h1,h0]
    change _ = (z+a.val 9*y+a.val 8*x+a.val 7)*(z+a.val 12*y+a.val 11*x+a.val 10)
    simp [c,rawSlot4_0,rawSlot4_1,rawSlot4_2,rawSlot4_3,rawSlot5_0,rawSlot5_1,rawSlot5_2,rawSlot5_3]
    ring)
  have h4 := step_wire' c x 3 v (by
    simp only [line,Finset.sum_range_succ,h3,h2,h1,h0]
    change _ = (u+(a.val 13+a.val 14*x+a.val 15*y+a.val 16*z))*
      (u+(a.val 17+a.val 18*x+a.val 19*y+a.val 20*z))
    simp [c,rawSlot6_0,rawSlot6_1,rawSlot6_2,rawSlot6_3,rawSlot6_4,rawSlot7_0,rawSlot7_1,rawSlot7_2,rawSlot7_3,rawSlot7_4]
    ring)
  simp only [readout,line,Finset.sum_range_succ,h4,h3,h2,h1,h0]
  have hr : (C (a.val 0)*monoLowerOutput r).eval x =
    a.val 0*(v+(a.val 21/a.val 0)*u+
      (a.val 22/a.val 0+(a.val 23/a.val 0)*x+(a.val 24/a.val 0)*y+(a.val 25/a.val 0)*z)) := by
    simp only [monoLowerOutput,eval_add,eval_mul,eval_C,eval_X]
    simp [v,u,lower,z,y,l,h,r,flatForward,eval_mul]
  rw [hr]
  simp [c,rawSlot8_0,rawSlot8_1,rawSlot8_2,rawSlot8_3,rawSlot8_4,rawSlot8_5]
  field_simp [a.property]
  ring

theorem compiler_free_output (a : Flat) :
    rawPoly 4 (freeToRaw 4 (freeFlatHomeo.symm a)) =
      C (a.val 0)*monoLowerOutput (flatForward a).2.2 := by
  rw [rawVector_eq,compiler_flat_output]

#print axioms compiler_flat_output
#print axioms compiler_free_output
end
end MF01.FourBoundary
