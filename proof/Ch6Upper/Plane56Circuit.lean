module

public import Ch6Upper.Plane56Chart

/-! One finite polynomial expression for the original chart and all its
   evaluations. A relation respected by the six operations holds at the output. -/
@[expose] public section
namespace Ch6Upper.Plane56
open Polynomial Ch6Upper.BoxInverse Ch6Upper.Eight55
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000

structure Ops (α : Type) where
  zero : α
  x : ℕ → α
  z : Fin 55 → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

def circuit {α : Type} (op : Ops α) : α :=
  let uq := (op.add (op.x 4) (op.mul (op.z 0) (op.x 3)))
  let ul := (op.add (op.x 5) (op.mul (op.z 1) (op.x 3)))
  let ue := (op.sub (op.sub (op.add (op.z 1) (op.z 1)) (op.mul (op.z 0) (op.z 0))) (op.mul (op.z 2) (op.add (op.z 2) (op.z 0))))
  let uh := (op.add (op.add (op.add (op.add (op.add (op.x 10) (op.mul (op.sub op.zero (op.z 0)) (op.x 9))) (op.mul ue (op.x 8))) (op.mul (op.z 3) (op.x 7))) (op.mul (op.z 4) (op.x 6))) (op.mul (op.z 5) (op.x 3)))
  let ui := (op.add uh (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 6) ul)) (op.mul (op.z 7) uq)) (op.mul (op.z 8) (op.x 2))) (op.mul (op.z 9) (op.x 1))))
  let uj := (op.add uq (op.add (op.add op.zero (op.mul (op.z 10) (op.x 2))) (op.mul (op.z 11) (op.x 1))))
  let ut := (op.mul ui uj)
  let um := (op.add ut (op.add (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 12) uh)) (op.mul (op.z 13) ul)) (op.mul (op.z 14) uq)) (op.mul (op.z 15) (op.x 2))) (op.mul (op.z 16) (op.x 1))))
  let ur := (op.add uh (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 17) ul)) (op.mul (op.z 18) uq)) (op.mul (op.z 19) (op.x 2))) (op.mul (op.z 20) (op.x 1))))
  let un := (op.add (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 21) uh)) (op.mul (op.z 22) ul)) (op.mul (op.z 23) uq)) (op.mul (op.z 24) (op.x 2))) (op.mul (op.z 25) (op.x 1)))
  let uk := (op.add (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 26) uh)) (op.mul (op.z 27) ul)) (op.mul (op.z 28) uq)) (op.mul (op.z 29) (op.x 2))) (op.mul (op.z 30) (op.x 1)))
  let ua := (op.add (op.sub (op.mul um um) (op.mul un un)) (op.mul (op.z 31) (op.sub (op.mul ur ur) (op.mul uk uk))))
  let ub := (op.sub (op.mul um ur) (op.mul un uk))
  let uf := (op.add ua (op.add (op.add (op.add (op.add (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 32) ub)) (op.mul (op.z 33) ut)) (op.mul (op.z 34) uh)) (op.mul (op.z 35) ul)) (op.mul (op.z 36) uq)) (op.mul (op.z 37) (op.x 2))) (op.mul (op.z 38) (op.x 1))) (op.mul (op.z 39) (op.x 0))))
  let ug := (op.add ua (op.add (op.add (op.add (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 40) ub)) (op.mul (op.z 41) ut)) (op.mul (op.z 42) uh)) (op.mul (op.z 43) ul)) (op.mul (op.z 44) uq)) (op.mul (op.z 45) (op.x 2))) (op.mul (op.z 46) (op.x 1))))
  let uout := (op.add (op.mul uf ug) (op.add (op.add (op.add (op.add (op.add (op.add (op.add (op.add op.zero (op.mul (op.z 47) ub)) (op.mul (op.z 48) ut)) (op.mul (op.z 49) uh)) (op.mul (op.z 50) ul)) (op.mul (op.z 51) uq)) (op.mul (op.z 52) (op.x 2))) (op.mul (op.z 53) (op.x 1))) (op.mul (op.z 54) (op.x 0))))
  uout

structure Sim {α β : Type} (op : Ops α) (t : Ops β) (S : α → β → Prop) : Prop where
  zero : S op.zero t.zero
  x : ∀ n, S (op.x n) (t.x n)
  z : ∀ i, S (op.z i) (t.z i)
  add : ∀ {a a' b b'}, S a a' → S b b' → S (op.add a b) (t.add a' b')
  sub : ∀ {a a' b b'}, S a a' → S b b' → S (op.sub a b) (t.sub a' b')
  mul : ∀ {a a' b b'}, S a a' → S b b' → S (op.mul a b) (t.mul a' b')

theorem circuit_sim {α β : Type} {op : Ops α} {t : Ops β} {S : α → β → Prop}
    (sim : Sim op t S) : S (circuit op) (circuit t) := by
  have uq := (sim.add (sim.x 4) (sim.mul (sim.z 0) (sim.x 3)))
  have ul := (sim.add (sim.x 5) (sim.mul (sim.z 1) (sim.x 3)))
  have ue := (sim.sub (sim.sub (sim.add (sim.z 1) (sim.z 1)) (sim.mul (sim.z 0) (sim.z 0))) (sim.mul (sim.z 2) (sim.add (sim.z 2) (sim.z 0))))
  have uh := (sim.add (sim.add (sim.add (sim.add (sim.add (sim.x 10) (sim.mul (sim.sub sim.zero (sim.z 0)) (sim.x 9))) (sim.mul ue (sim.x 8))) (sim.mul (sim.z 3) (sim.x 7))) (sim.mul (sim.z 4) (sim.x 6))) (sim.mul (sim.z 5) (sim.x 3)))
  have ui := (sim.add uh (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 6) ul)) (sim.mul (sim.z 7) uq)) (sim.mul (sim.z 8) (sim.x 2))) (sim.mul (sim.z 9) (sim.x 1))))
  have uj := (sim.add uq (sim.add (sim.add sim.zero (sim.mul (sim.z 10) (sim.x 2))) (sim.mul (sim.z 11) (sim.x 1))))
  have ut := (sim.mul ui uj)
  have um := (sim.add ut (sim.add (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 12) uh)) (sim.mul (sim.z 13) ul)) (sim.mul (sim.z 14) uq)) (sim.mul (sim.z 15) (sim.x 2))) (sim.mul (sim.z 16) (sim.x 1))))
  have ur := (sim.add uh (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 17) ul)) (sim.mul (sim.z 18) uq)) (sim.mul (sim.z 19) (sim.x 2))) (sim.mul (sim.z 20) (sim.x 1))))
  have un := (sim.add (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 21) uh)) (sim.mul (sim.z 22) ul)) (sim.mul (sim.z 23) uq)) (sim.mul (sim.z 24) (sim.x 2))) (sim.mul (sim.z 25) (sim.x 1)))
  have uk := (sim.add (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 26) uh)) (sim.mul (sim.z 27) ul)) (sim.mul (sim.z 28) uq)) (sim.mul (sim.z 29) (sim.x 2))) (sim.mul (sim.z 30) (sim.x 1)))
  have ua := (sim.add (sim.sub (sim.mul um um) (sim.mul un un)) (sim.mul (sim.z 31) (sim.sub (sim.mul ur ur) (sim.mul uk uk))))
  have ub := (sim.sub (sim.mul um ur) (sim.mul un uk))
  have uf := (sim.add ua (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 32) ub)) (sim.mul (sim.z 33) ut)) (sim.mul (sim.z 34) uh)) (sim.mul (sim.z 35) ul)) (sim.mul (sim.z 36) uq)) (sim.mul (sim.z 37) (sim.x 2))) (sim.mul (sim.z 38) (sim.x 1))) (sim.mul (sim.z 39) (sim.x 0))))
  have ug := (sim.add ua (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 40) ub)) (sim.mul (sim.z 41) ut)) (sim.mul (sim.z 42) uh)) (sim.mul (sim.z 43) ul)) (sim.mul (sim.z 44) uq)) (sim.mul (sim.z 45) (sim.x 2))) (sim.mul (sim.z 46) (sim.x 1))))
  have uout := (sim.add (sim.mul uf ug) (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add (sim.add sim.zero (sim.mul (sim.z 47) ub)) (sim.mul (sim.z 48) ut)) (sim.mul (sim.z 49) uh)) (sim.mul (sim.z 50) ul)) (sim.mul (sim.z 51) uq)) (sim.mul (sim.z 52) (sim.x 2))) (sim.mul (sim.z 53) (sim.x 1))) (sim.mul (sim.z 54) (sim.x 0))))
  exact uout

noncomputable def analyticOps : Ops (VecN 55 → ℝ[X]) where
  zero := fun _ => 0
  x n := fun _ => X ^ n
  z i := fun v => C (v i)
  add p q := fun v => p v + q v
  sub p q := fun v => p v - q v
  mul p q := fun v => p v * q v

theorem chart_formula : circuit analyticOps = output := by
  funext z
  unfold circuit analyticOps
  simp only [output,F,G,W,Wp,A,B,K,N,R,M,V,U,T,I,J,H,L,Q,Hpoly,Rpoly,Qpoly,
    rLin,rLinAux,eighth,two_mul,map_add,map_sub,map_neg,map_mul,sq,pow_zero,pow_one,zero_sub]

#print axioms circuit_sim
#print axioms chart_formula

end Ch6Upper.Plane56
