import KSFullUnaryMask

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ Sec Data V)
open KSPlane (Δ Cell reindex jump grid)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

structure Cochain (U : Data A) (f g : KSDeck.R × KSDeck.R) where
  atSlot : Fin 4 → Fin 4 → Word → Coef A
  focus : ∀ i j, order (length i j) (atSlot i j)
  equivariance : ∀ i j, (transport U).equivariant (atSlot i j)
  closed : ∀ s i j,
    product f g (fun r t => atSlot r t s) i j +
      signed i j (delta (length i j) (atSlot i j) s) = 0

variable {M : Type} [AddCommGroup M]
variable {N : Type} [AddCommGroup N]
variable {E : Pair M} {F : Pair N} {U : Data A} {f g : KSDeck.R × KSDeck.R}

def Coupling.full (C : Coupling E F (KSUnary.transport U) f g) (x : Arrow E) (y : Arrow F) :
    Cochain U f g :=
  ⟨C.entry x y,C.focus x y,C.transport x y,C.closed x y⟩

namespace Cochain
variable (q : Cochain U f g)

def initial (s : Word) (m : Γ) : Both (Sec A) := fun i j => q.atSlot i j s m

def row (n : ℕ) : (grid A).Row n := fun w => mask n (q.initial (word w.2) w.1)

theorem moves (n i : ℕ) (w : Γ × Cell (n+1)) (j k : Fin 4) :
    (KSPlane.nerve U).r n i (q.row n) w j k =
      if n=length j k then q.atSlot j k (omitAt i (word w.2)) w.1 else 0 := by
  change U.move (jump w i)
    (if n=length j k then
       q.atSlot j k (word (reindex w i).2) (reindex w i).1 else 0) = _
  by_cases e : n=length j k
  · subst n
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact shifted U _ _ (q.focus _ _) (q.equivariance _ _) w i
  rw [ite_eq_right e,ite_eq_right e,map_zero]

theorem alt (n i : ℕ) (w : Γ × Cell (n+1)) (j k : Fin 4) :
    (KSPlane.nerve U).alt n i (q.row n) w j k =
      (-1:ℤ)^i • (if n=length j k then q.atSlot j k (omitAt i (word w.2)) w.1 else 0) := by
  simp only [Nerve.alt,neg_one_pow_eq_ite,Nat.even_iff]
  split
  · rw [q.moves,one_smul]
  erw [AddMonoidHom.neg_apply,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,q.moves,neg_one_smul]
  rfl

theorem totalFace (n : ℕ) (w : Γ × Cell (n+1)) (j k : Fin 4) :
    (KSPlane.nerve U).horizontal n (q.row n) w j k =
      if n=length j k then delta n (q.atSlot j k) (word w.2) w.1 else 0 := by
  let E : (grid A).Row (n+1) →+ Sec A :=
    { toFun := fun x => x w j k
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change E ((KSPlane.nerve U).horizontal n (q.row n)) = _
  rw [Nerve.horizontal,Nerve.applySlice,map_sum]
  have u (i : ℕ) : E ((KSPlane.nerve U).alt n i (q.row n)) =
      (-1:ℤ)^i • (if n=length j k then q.atSlot j k (omitAt i (word w.2)) w.1 else 0) :=
    q.alt n i w j k
  simp only [u]
  split
  · simp only [delta,Finset.sum_apply,Pi.smul_apply]
  simp only [smul_zero,Finset.sum_const_zero]

end Cochain

end
end KSUnary