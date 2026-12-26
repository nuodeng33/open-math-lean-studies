module

public import TensorFrontiers.TR19.Hopf.Reflection

/-! Products of three nested hemisphere functionals. The boundary splits into the three coordinate boundaries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

structure Family (X : Type) [Zero X] [InvolutiveNeg X] where
  top : ℕ
  good : List X → Prop
  away : ∀ l, good l → ∀ x ∈ l, x ≠ 0
  run : ℕ → Cochain X →+ Bit
  single : ∃ x, ∀ f, run 0 f = f [x]
  step : ∀ i f, run (i+1) (cob f) = run i (f+antipode f)
  support : ∀ i, i < top → ∀ f : Cochain X,
    (∀ l : List X, l.length = i+1 → good l → f l = 0) → run i f = 0

variable {X Y Z : Type} [Zero X] [Zero Y] [Zero Z]
    [InvolutiveNeg X] [InvolutiveNeg Y] [InvolutiveNeg Z]
    (P : Family X) (Q : Family Y) (R : Family Z)

def actX : Action X Y Z := ⟨Neg.neg,id,id,Prod.fst⟩
def actY : Action X Y Z := ⟨id,Neg.neg,id,fun a => a.2.1⟩
def actZ : Action X Y Z := ⟨id,id,Neg.neg,fun a => a.2.2⟩

def total (i j k : ℕ) : Form X Y Z →+ Bit :=
  AddMonoidHom.mk' (fun f => P.run i fun x => Q.run j fun y => R.run k fun z => f (x,y,z))
    (by
      intro f g
      change P.run i _ = P.run i _ + P.run i _
      rw [← map_add]
      apply congrArg (P.run i)
      funext x
      rw [Pi.add_apply,← map_add]
      apply congrArg (Q.run j)
      funext y
      rw [Pi.add_apply,← map_add]
      rfl)

theorem total_def (i j k : ℕ) (f : Form X Y Z) :
    total P Q R i j k f = P.run i fun x => Q.run j fun y => R.run k fun z => f (x,y,z) := rfl

variable {i j k : ℕ}

theorem total_zero (hi : i < P.top) (hj : j < Q.top) (hk : k < R.top)
    {f : Form X Y Z}
    (hg : ∀ (x : List X) (y : List Y) (z : List Z), x.length=i+1 → y.length=j+1 →
      z.length=k+1 → P.good x → Q.good y → R.good z → f (x,y,z) = 0) :
    total P Q R i j k f = 0 := by
  rw [total_def]
  apply P.support i hi
  intro x hx hP
  apply Q.support j hj
  intro y hy hQ
  apply R.support k hk
  exact fun z hz hR => hg x y z hx hy hz hP hQ hR

theorem total_congr (hi : i < P.top) (hj : j < Q.top) (hk : k < R.top)
    {f g : Form X Y Z}
    (he : ∀ C, degree C = i+j+k+3 → Clean C → f C = g C) :
    total P Q R i j k f = total P Q R i j k g := by
  have hz : total P Q R i j k (f+g) = 0 := by
    apply total_zero P Q R hi hj hk
    intro x y z hx hy hzz hP hQ hR
    rw [Pi.add_apply,he _ (by simp only [degree]; omega)
      ⟨P.away x hP,Q.away y hQ,R.away z hR⟩,twice]
  rw [map_add] at hz
  grind

theorem total_base : total P Q R 0 0 0 base = 1 := by
  obtain ⟨x,hx⟩ := P.single
  obtain ⟨y,hy⟩ := Q.single
  obtain ⟨z,hz⟩ := R.single
  rw [total_def,hx,hy,hz]
  simp [base,Populated]

variable (i j k : ℕ) (f : Form X Y Z)

theorem total_dx : total P Q R i j k (dx f) =
    P.run i (cob fun x => Q.run j fun y => R.run k fun z => f (x,y,z)) := by
  rw [total_def]
  apply congrArg (P.run i)
  funext x
  rw [cob_through]
  apply congrArg (Q.run j)
  funext y
  rw [cob_through]
  rfl

theorem total_dy : total P Q R i j k (dy f) =
    P.run i fun x => Q.run j (cob fun y => R.run k fun z => f (x,y,z)) := by
  rw [total_def]
  apply congrArg (P.run i)
  funext x
  apply congrArg (Q.run j)
  funext y
  rw [cob_through]
  rfl

theorem total_dx_zero (h : ∀ y z, f ([],y,z) = 0) : total P Q R 0 j k (dx f) = 0 := by
  obtain ⟨x,hx⟩ := P.single
  rw [total_dx,hx,cob_cons,cob_nil,add_zero]
  simp only [h]
  change Q.run j (fun _ => R.run k 0) = 0
  rw [map_zero]
  exact map_zero _

theorem total_dy_zero (h : ∀ x z, f (x,[],z) = 0) : total P Q R i 0 k (dy f) = 0 := by
  obtain ⟨y,hy⟩ := Q.single
  rw [total_dy]
  simp only [hy,cob_cons,cob_nil,add_zero,h]
  change P.run i (fun _ => R.run k 0) = 0
  rw [map_zero]
  exact map_zero _

theorem total_dz_zero (h : ∀ x y, f (x,y,[]) = 0) : total P Q R i j 0 (dz f) = 0 := by
  obtain ⟨z,hz⟩ := R.single
  rw [total_def]
  simp only [dz,hz,cob_cons,cob_nil,add_zero,h]
  change P.run i (fun _ => Q.run j 0) = 0
  rw [map_zero]
  exact map_zero _

theorem total_dx_succ : total P Q R (i+1) j k (dx f) =
    total P Q R i j k (f+pull Neg.neg id id f) := by
  rw [total_dx,P.step,total_def]
  apply congrArg (P.run i)
  funext x
  rw [Pi.add_apply]
  unfold antipode
  rw [← map_add]
  apply congrArg (Q.run j)
  funext y
  rw [Pi.add_apply,← map_add]
  simp [pull]
  rw [← map_add]
  rfl

theorem total_dy_succ : total P Q R i (j+1) k (dy f) =
    total P Q R i j k (f+pull id Neg.neg id f) := by
  rw [total_dy,total_def]
  apply congrArg (P.run i)
  funext x
  rw [Q.step]
  apply congrArg (Q.run j)
  funext y
  rw [Pi.add_apply]
  unfold antipode
  rw [← map_add]
  simp [pull]
  rw [← map_add]
  rfl

theorem total_dz_succ : total P Q R i j (k+1) (dz f) =
    total P Q R i j k (f+pull id id Neg.neg f) := by
  rw [total_def,total_def]
  apply congrArg (P.run i)
  funext x
  apply congrArg (Q.run j)
  funext y
  change R.run (k+1) (cob (fun z => f (x,y,z))) = _
  rw [R.step]
  apply congrArg (R.run k)
  funext z
  simp [antipode,pull]

end TensorFrontiers.TR19.Hopf
