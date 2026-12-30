import ChordCentre

namespace CycleRead
open Polynomial Finset
noncomputable section

variable {m h d : ℕ}

def step (m : ℕ) (c : ℤ) : ℤ[X] := X-C (centre m c)
def ray (m : ℕ) (c : ℤ) {d : ℕ} (i : Fin (d+1)) : ℤ[X] :=
    C ((m : ℤ)^(d-i.val)) * (step m c)^i.val
def joint (m : ℕ) (c : ℤ) {d : ℕ} (T : Fin (d+1) → ℤ[X]) :=
    ∑ i, ray m c i * T i

theorem moved (m : ℕ) (c : ℤ) (T : Fin (d+1) → ℤ[X]) :
    taylor (centre m c) (joint m c T) =
      encode m (fun i => taylor (centre m c) (T i)) := by
  simp only [joint, encode, map_sum, ray, step, digit, taylor_mul, taylor_pow,
    taylor_C, taylor_X_sub_C]

theorem all_digits (hm : 0 < m) (ho : Odd h) (hd : m^d ∣ h) {c : ℤ}
    {T : Fin (d+1) → ℤ[X]} (ht : X^h+1 ∣ joint m c T) (i : Fin (d+1)) :
    (m : ℤ) ∣ (T i).eval (-1) := by
  have hh := (taylorAlgHom (centre m c)).map_dvd ht
  change taylor (centre m c) (X^h+1) ∣ taylor (centre m c) (joint m c T) at hh
  rw [moved] at hh
  have he := expose hm (factor (shifted hm ho hd c) hh) i
  rwa [taylor_coeff_zero, read_centre] at he

theorem neighboring (m : ℕ) (c : ℤ) (i j : Fin (d+1)) (he : i.val+1=j.val) :
    step m c * ray m c i = C (m : ℤ) * ray m c j := by
  unfold ray
  rw [show d-i.val=d-j.val+1 by omega,←he,pow_succ (step m c),
    pow_succ (m : ℤ),map_mul]
  ring

end
end CycleRead
