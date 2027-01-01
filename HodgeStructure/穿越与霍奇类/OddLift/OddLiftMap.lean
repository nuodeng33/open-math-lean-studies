import OddLiftNorm

namespace OddLift

open Matrix Module TensorProduct

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

def Fits (A H : Matrix ι ι R) : Prop := A*H=H*A ∧ H^2=A^3+A

theorem push (f : R →+* S) {A H : Matrix ι ι R} (h : Fits A H) :
    Fits (f.mapMatrix A) (f.mapMatrix H) := by
  unfold Fits
  rw [← map_mul, ← map_mul, ← map_pow, ← map_pow, ← map_add,h.1,h.2]
  exact ⟨rfl, rfl⟩

def Line (A : Matrix ι ι R) (a : R) (v : ι → R) (j : ι) : Prop :=
  v j = 1 ∧ A *ᵥ v = a • v ∧ ∀ w : ι → R, A *ᵥ w = a • w → w = w j • v

omit [DecidableEq ι] in
theorem normalized {A : Matrix ι ι R} {a : R} {v : ι → R} {j : ι}
    (h : Line A a v j) : v j = 1 := h.1

end OddLift
