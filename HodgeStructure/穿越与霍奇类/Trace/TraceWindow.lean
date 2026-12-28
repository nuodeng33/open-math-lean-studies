import TraceLocal

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

open OrderWindow

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  {N M : Matrix ι ι K} {D q b : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem Data.more {j n : ℕ} (J : Data N M D q) (h : J.fee j) (hj : j ≤ n) :
    J.fee n := by
  obtain ⟨c,hc⟩ := h
  refine ⟨J.u^(n-j)*c,?_⟩
  rw [map_mul,map_pow,hc,← mul_assoc,pow_sub_mul_pow _ hj]

/-- The only shared coefficients over all the positive orders are N
and M. In particular a coherent lift induces such a family. -/
def Fits (N M : Matrix ι ι K) (D q b : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ q → ∃ J : Data N M D j, J.fee b

omit [IsAlgClosed K] [CharZero K] in
theorem uniform_upper (F : ∀ j, 1 ≤ j → j ≤ q → Data N M D j) :
    ∀ j (hj : 1 ≤ j) (hj' : j ≤ q), (F j hj hj').fee ((2*q-1)*D) :=
  fun j hj hj' => (F j hj hj').more ((F j hj hj').upper hj)
    (Nat.mul_le_mul_right _ (by omega))

/-- N = U V, with columns of U any basis for im N.  Only the
small matrix V M U enters the window size. -/
theorem local_window (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D)
    (h : ¬ IsNilpotent (V*M*U)) (hq : modes (V*M*U) ≤ q)
    (hc : Fits N M D q b) :
    (2*(q-modes (V*M*U))+1)*D ≤ b := by
  apply pole_window h hq
  intro j hj hj' hh
  obtain ⟨J,hJ⟩ := hc j hj hj'
  apply J.lower hj hd hn _ hJ
  rw [hN, Matrix.mul_assoc, rectangular_trace U (V*M) hj]
  exact hh

theorem local_dimension (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D)
    (h : ¬ IsNilpotent (V*M*U)) (hq : Fintype.card κ ≤ q)
    (hc : Fits N M D q b) :
    (2*(q-Fintype.card κ)+1)*D ≤ b := by
  have ht := modes_le (V*M*U)
  exact (Nat.mul_le_mul_right D (show 2*(q-Fintype.card κ)+1 ≤
    2*(q-modes (V*M*U))+1 by omega)).trans
    (local_window U V hN hn hd h (ht.trans hq) hc)

/-- Price of an actual collection, with no trace-to-pole premise. -/
theorem joint_bounds (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D)
    (h : ¬ IsNilpotent (V*M*U)) (hq : modes (V*M*U) ≤ q)
    (F : ∀ j, 1 ≤ j → j ≤ q → Data N M D j) :
    ∃ b, IsLeast {b : ℕ | ∀ j (hj : 1 ≤ j) (hj' : j ≤ q), (F j hj hj').fee b} b ∧
      (2*(q-modes (V*M*U))+1)*D ≤ b ∧ b ≤ (2*q-1)*D := by
  let P := fun b : ℕ => ∀ j (hj : 1 ≤ j) (hj' : j ≤ q), (F j hj hj').fee b
  have hu : P ((2*q-1)*D) := uniform_upper F
  have he : ∃ b, P b := ⟨_,hu⟩
  have hv := Nat.find_spec he
  exact ⟨Nat.find he,⟨hv,fun _ h' => Nat.find_min' he h'⟩,
    local_window U V hN hn hd h hq (fun j hj hj' => ⟨_,hv j hj hj'⟩),
    Nat.find_min' he hu⟩

/-- The contrapositive applies separately to each choice of the raw lift. -/
theorem must_be_nilpotent (U : Matrix ι κ K) (V : Matrix κ ι K)
    (hN : N = U*V) (hn : N*N = 0) (hd : 0 < D)
    (hq : Fintype.card κ ≤ q) (hc : Fits N M D q b)
    (ht : b < (2*(q-Fintype.card κ)+1)*D) :
    IsNilpotent (V*M*U) :=
  by_contradiction fun h => ht.not_ge (local_dimension U V hN hn hd h hq hc)

end TraceCost
end
