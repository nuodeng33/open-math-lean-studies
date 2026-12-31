import DiFiber

/-! Reachability in the original cyclic group. No assumed lift or
inverse theorem is an input of the main statement. -/
namespace DiOdd
open Finset DiQuot
variable {d : ℕ} {I : Type*} [DecidableEq I]
    {A B S : Finset I} {w v : I → ZMod d}

def lift (hd : Odd d) (x : ZMod d) : ZMod (2*d) :=
  (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hd)).symm (1,x)

theorem liftUnit (hd : Odd d) {x : ZMod d} (hu : IsUnit x) :
    IsUnit (lift hd x) := by
  have hh : IsUnit ((1 : ZMod 2),x) := Prod.isUnit_iff.mpr ⟨isUnit_one,hu⟩
  exact hh.map (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hd)).symm

theorem downLift (hd : Odd d) (x : ZMod d) : π d (lift hd x) = x := by
  let e := ZMod.chineseRemainder (Nat.coprime_two_left.mpr hd)
  have hh : e (e.symm (1,x)) = (1,x) := e.apply_symm_apply _
  let : NeZero (2*d) := ⟨by have := Nat.odd_iff.mp hd; omega⟩
  have hp (z : ZMod (2*d)) : π d z = (e z).2 := by
    rw [← ZMod.natCast_zmod_val z,map_natCast,map_natCast]
    simp
  rw [hp]
  exact congrArg Prod.snd hh

def turn (A : Finset I) (w : I → ZMod d) (i : I) : ZMod d :=
  if i ∈ A then -w i else w i

inductive Route (S : Finset I) : (I → ZMod d) → (I → ZMod d) → Prop
  | refl (w : I → ZMod d) : Route S w w
  | step (w : I → ZMod d) (A : Finset I) (sub : A ⊆ S)
      (len : (Odd A.card ∧ A.card ≤ d) ∨ A.card = 2)
      (eq : ∑ i ∈ A, w i = (0 : ZMod d)) : Route S w (turn A w)
  | trans {x y z : I → ZMod d} : Route S x y → Route S y z → Route S x z

theorem turnUnit (hu : ∀ i ∈ S, IsUnit (w i)) (A : Finset I) :
    ∀ i ∈ S, IsUnit (turn A w i) := by
  intro i hi
  unfold turn
  split
  · exact (hu _ hi).neg
  · exact hu _ hi

theorem project (A : Finset I) (x : I → ZMod (2*d)) :
    (fun i => π d (DiPath.flip A x i)) = turn A (fun i => π d (x i)) := by
  funext i
  by_cases hi : i ∈ A <;> simp [DiPath.flip,turn,hi]

theorem projectPath (hd : Odd d) {x y : I → ZMod (2*d)}
    (hu : ∀ i ∈ S, IsUnit (x i)) (h : DiPath.Path S x y) :
    Route S (fun i => π d (x i)) (fun i => π d (y i)) := by
  let : NeZero (2*d) := ⟨by have := Nat.odd_iff.mp hd; omega⟩
  induction h with
  | refl => exact Route.refl _
  | small w A sub len eq =>
    rw [project]
    have hodd := DiSplit.halfOdd hd (fun i hi => hu _ (sub hi)) eq
    apply Route.step _ _ sub (Or.inl ⟨Nat.odd_iff.mpr hodd,len⟩)
    rw [← map_sum,eq,map_natCast,ZMod.natCast_self]
  | pair w A sub len eq =>
    rw [project]
    apply Route.step _ _ sub (Or.inr len)
    rw [← map_sum,eq,map_zero]
  | trans h1 _ ih ih' => exact (ih hu).trans (ih' (DiFiber.stable h1 hu))

theorem reaches (hd : Odd d) (len : 2*d ≤ S.card+3)
    (hu : ∀ i ∈ S, IsUnit (w i)) (sub : A ⊆ S)
    (eq : ∑ i ∈ A, w i = 0) : Route S w (turn A w) := by
  let : NeZero (2*d) := ⟨by have := Nat.odd_iff.mp hd; omega⟩
  let x := fun i => lift hd (w i)
  have hx (i : I) (hi : i ∈ S) : IsUnit (x i) := liftUnit hd (hu _ hi)
  have px : (fun i => π d (x i)) = w := funext fun i => downLift hd (w i)
  have pe : π d (∑ i ∈ A, x i) = 0 := by
    rw [map_sum]
    simpa [x,downLift] using eq
  have h := projectPath hd hx (DiPath.reach hd len hx sub pe)
  rwa [project,px] at h

theorem fromCharge (hd : Odd d) (len : 2*d ≤ S.card+3)
    (hu : ∀ i ∈ S, IsUnit (w i)) (asub : A ⊆ S) (bsub : B ⊆ S)
    (eq : (∑ i ∈ A, w i) = (∑ i ∈ B, w i)) :
    Route S (turn A w) (turn B w) := by
  let : NeZero (2*d) := ⟨by have := Nat.odd_iff.mp hd; omega⟩
  let x := fun i => lift hd (w i)
  have hx (i : I) (hi : i ∈ S) : IsUnit (x i) := liftUnit hd (hu _ hi)
  have px : (fun i => π d (x i)) = w := funext fun i => downLift hd (w i)
  have pe : π d (∑ i ∈ A, x i) = π d (∑ i ∈ B, x i) := by
    rw [map_sum,map_sum]
    simpa [x,downLift] using eq
  have h := projectPath hd (DiPath.flipUnit hx A)
    ((DiFiber.charge hd len hx asub bsub).mpr pe)
  rwa [project,project,px] at h

end DiOdd
