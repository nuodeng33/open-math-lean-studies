import PuExtract

noncomputable section
open Finset

namespace Punctured

variable {A B I : Type} [CommRing A] [AddCommGroup B] {C D : Page}
  {G : ℕ → AddSubgroup A} {p : ℕ} {x u : A} {s : Finset I} {z : I → ℕ → A}

theorem exact_values (d : Support G p x s z B C) (hp : 2 ≤ p)
    (T : Tower (2*p-2) C D) (hu : u ∈ G p)
    (h : T.view.f (d.res (d.rho (axis u))) ∈ products D (2*p-2) T.poles) :
    ∃ k : I → ℤ, u = ∑ i ∈ s, (k i : A) * vert x p (z i) := by
  apply d.extract hu
  have deg := d.deg (axis_grade hu)
  apply T.clean _ (sum_products h)
  rw [show 2*p-2+2 = 2*p by omega]
  exact deg

variable {K : Type} [AddCommGroup K]

theorem hit_value (d : Support G p x s z B C) (hp : 2 ≤ p)
    (T : Tower (2*p-2) C D) (hu : u ∈ G p)
    (h : T.view.f (d.res (d.rho (axis u))) ∈ products D (2*p-2) T.poles)
    (f : A →+ K) (hf : f u ≠ 0) :
    ∃ i ∈ s, f (vert x p (z i)) ≠ 0 := by
  obtain ⟨k,eq⟩ := exact_values d hp T hu h
  by_contra! bad
  apply hf
  rw [eq,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [← zsmul_eq_mul,map_zsmul,bad i hi,zsmul_zero]

theorem single_test (d : Support G p x s z B C) (hp : 2 ≤ p)
    (T : Tower (2*p-2) C D) (hu : u ∈ G p)
    (h : T.view.f (d.res (d.rho (axis u))) ∈ products D (2*p-2) T.poles)
    (f : A →+ K) (e : K) (m : ℕ) (order : ∀ k : ℤ, k • e = 0 → (m:ℤ) ∣ k)
    (q : ℤ) (probe : f u = q • e) (hq : q ≠ 0) (large : q.natAbs < m) :
    ∃ i ∈ s, f (vert x p (z i)) ≠ 0 := by
  apply hit_value d hp T hu h f
  intro zq
  rw [probe] at zq
  have hm := Int.le_of_dvd (show 0 < (q.natAbs : ℤ) by omega)
      (show (m:ℤ) ∣ (q.natAbs : ℤ) by
        rcases le_total 0 q with k | k
        · rw [Int.natCast_natAbs,abs_of_nonneg k]
          exact order q zq
        · rw [Int.natCast_natAbs,abs_of_nonpos k]
          exact dvd_neg.mpr (order q zq))
  omega

end Punctured
