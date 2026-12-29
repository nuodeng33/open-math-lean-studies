import FiberJoin

noncomputable section
namespace TraceLimit
open Matrix Finset Equiv

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}

def shorten (D H : Matrix ι ι R) (σ : Perm (Fin n)) (i j : Fin n) (hij : i ≠ j) : R :=
  ∑ f : {k // k ≠ j} → ι,
    let u := rep j (f ⟨i,hij⟩) f
    H (u (σ j)) (u i) * ∏ k ∈ (univ.erase j).erase i, D (u (σ k)) (u k)

omit [DecidableEq ι] in
theorem fuse (D : Matrix ι ι R) (σ : Perm (Fin n)) (i j : Fin n)
    (hi : σ i = j) (hij : i ≠ j) :
    loop D σ = shorten D (D*D) σ i j hij := by
  rw [loop,expand j]
  exact sum_congr rfl fun f _ => join D σ i j hi hij f

variable {G : Type*} [AddCommGroup G]

omit [DecidableEq ι] in
theorem eraseMoved (D : Matrix ι ι R) (m : R →+ G)
    (kill : ∀ (σ : Perm (Fin n)) (i j : Fin n) (_ : σ i = j) (hij : i ≠ j),
      m (shorten D (D*D) σ i j hij) = 0)
    (σ : Perm (Fin n)) (h : σ ≠ 1) : m (loop D σ) = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt Equiv.ext h)
  change σ i ≠ i at hi
  rw [fuse D σ i (σ i) rfl hi.symm]
  exact kill _ _ _ rfl _

omit [DecidableEq ι] in
theorem overSize (D : Matrix ι ι R) (m : R →+ G) (hn : Fintype.card ι < n)
    (kill : ∀ (σ : Perm (Fin n)) (i j : Fin n) (_ : σ i = j) (hij : i ≠ j),
      m (shorten D (D*D) σ i j hij) = 0) :
    m (D.trace ^ n) = 0 := by
  have h := congrArg m (allCycles D hn)
  rw [map_zero,map_sum,Finset.sum_eq_single 1] at h
  · simpa [straight] using h
  · intro σ _ hs
    have hd := eraseMoved D m kill σ hs
    rw [← zsmul_eq_mul,map_zsmul,hd,smul_zero]
  · simp

omit [DecidableEq ι] in
theorem squareZero (D : Matrix ι ι R) (hd : D*D = 0) (hn : Fintype.card ι < n) :
    D.trace ^ n = 0 := by
  refine overSize D (AddMonoidHom.id R) hn ?_
  intros
  simp [hd,shorten]

end TraceLimit
