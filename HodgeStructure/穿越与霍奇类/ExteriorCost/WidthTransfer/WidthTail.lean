import WidthCompanion

/-! Sufficiency of the approximant identity for a final block at the exact
remaining thickness. Its coefficients need not be scalars. -/

namespace WidthTransfer

section Coefficients
variable {R : Type*} [CommRing R] {w : R}

theorem effective {p b d n ell : ℕ} {res S J u N L : R}
    (hw : w^n=0) (h : n=p+b+d+ell) (hs : S=1+w^d*N)
    (hres : res = w^b*((S-1)*J)+w^(n-p)*L) :
    (w^p*u)*res = w^(n-ell)*N*(u*J) := by
  have hp : p + (n-p) = n := by omega
  rw [hres, hs, add_sub_cancel_left, show n-ell = p+b+d by omega]
  calc
    _ = w^(p+b+d)*N*(u*J) + w^(p+(n-p))*(u*L) := by
      simp only [pow_add]
      ring
    _ = _ := by rw [hp, hw, zero_mul, add_zero]

theorem assemble {a m b q k : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b)
    (r : ℕ → ℕ) (polyCoeff : ℕ → R) (θ S J u N L : R)
    (hw : w^(b*(a*m)+q)=0) (hs : S=1+w^(b-2+q)*N)
    (hstride : lengthAt r (k+1)=b)
    (hres : θ^b - poly θ r polyCoeff (k+1) =
       w^b*((S-1)*J) + w^(b*(a*m)+q-b*(2*a-2)*cut (a*m) (2*a-2))*L)
    (v : ℕ → R) :
    let h := w^(b*(2*a-2)*cut (a*m) (2*a-2))*u
    let ell := tail b (rem (a*m) (2*a-2))
    2 ≤ ell ∧
    h*lastRow θ r polyCoeff v k -
       lastRow θ r polyCoeff (follow θ r 0 (fun j => h*firstRows θ r v j)) k =
    w^(b*(a*m)+q-ell)*N*(u*J)*v 0 := by
  obtain ⟨h₁,h₂⟩ := lengths ha hm
  obtain ⟨hmin,hsize⟩ := terminal hb h₁ h₂ q
  dsimp only
  refine ⟨hmin,?_⟩
  rw [companion,hstride,effective hw hsize hs hres]

end Coefficients

section Matrices
variable {R : Type*} [Ring R] {w : R}

theorem vanishing {ell n : ℕ} {N U : R}
    (hu : IsUnit U) (hker : ∀ x, w^(n-ell)*x=0 ↔ w^ell ∣ x) :
    w^(n-ell)*N*U=0 ↔ w^ell ∣ N := by
  rw [hu.mul_left_eq_zero, hker]

theorem first {ell n : ℕ} {N U : R}
    (h : 2 ≤ ell) (hu : IsUnit U) (hker : ∀ x, w^(n-ell)*x=0 ↔ w^ell ∣ x)
    (hn : ¬ w^2 ∣ N) :
    w^(n-ell)*N*U ≠ 0 := by
  intro he
  exact hn (dvd_trans (pow_dvd_pow _ h) ((vanishing hu hker).1 he))

end Matrices

end WidthTransfer
