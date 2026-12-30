import KSFinalHdPrecision

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

/-- Rows and columns may be arbitrary, repeated and nonconsecutive. -/
def minor (h : ℕ → R) (f g : Fin d → ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => h (f i + g j)

def Controls (h : ℕ → R) (d : ℕ) :=
  ∀ f g : Fin d → ℕ, leading h d ∣ (minor h f g).det

theorem cofactor_dvd (h : ℕ → R) (hc : Controls h d) (j : Fin (d+1)) :
    leading h d ∣ test h d j := by
  unfold test
  exact dvd_mul_of_dvd_right (hc (fun i => i.val) (fun i => (j.succAbove i).val)) _

theorem read_scaled (h : ℕ → R) (c : R) (q : Fin (d+1) → R) (i : ℕ) :
    read h (fun j => c * q j) i = c * read h q i := by
  simp [read, Finset.mul_sum, mul_assoc]

theorem normalise [IsDomain R] (h : ℕ → R) (hc : Controls h d)
    (hn : leading h d ≠ 0) :
    ∃ q : Fin (d+1) → R, q (Fin.last d) = 1 ∧
      (∀ i, i < d → read h q i = 0) ∧
      leading h (d+1) = leading h d * read h q d := by
  choose q hq using cofactor_dvd h hc
  have e : test h d = fun j => leading h d * q j := funext hq
  refine ⟨q, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hn
    rw [← hq, last_test, mul_one]
  · intro i hi
    have hz := earlier_zero h d i hi
    rw [e, read_scaled] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn
  · rw [← next_leading h d, e, read_scaled]

end OneDet
end KSFinal
