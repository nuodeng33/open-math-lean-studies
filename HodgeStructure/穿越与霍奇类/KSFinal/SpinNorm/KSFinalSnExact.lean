import KSFinalSnPeak

namespace KSFinal
namespace SpinNorm

theorem positive {S T : Mask} (r : Rich T) (d : ℤ) (x y : Bag)
    (h : Tied d x y) (sx : Supported S x) (sy : Supported T y)
    (hy : ∀ k, 0 ≤ y k) (hd : 0 ≤ d) : Tight S T x y := by
  rcases hd.eq_or_lt with eq | hp
  · subst d
    have ey : y = 0 := by
      funext k
      have ub : y k ≤ total y :=
        Finset.single_le_sum (f := y) (fun i _ => hy i) (Finset.mem_univ k)
      rw [h.2] at ub
      exact le_antisymm (by simpa using ub) (hy k)
    have ex : x = 0 := by funext k; simp [h.1 k, ey]
    rw [ex,ey]
    exact tight_zero _ _
  rcases peak hp h.2 hy with ⟨i, ip, alone⟩ | ⟨i,j,n,ip,jp,lo⟩
  · exact tower r h sx sy i ip alone
  obtain ⟨fx, fy⟩ := fit_duo h n ip jp lo
  apply Tight.extend (tile_duo n) sx sy fx fy
  have h' (k : Slot) : 0 ≤ (y - duo i j) k := by
    by_cases a : k = i
    · subst k; simp [duo, unitAt, n]; omega
    by_cases b : k = j
    · subst k; simp [duo, unitAt, a]; omega
    simpa [duo, unitAt, a, b] using hy k
  exact positive r (d-1) _ _ (h.sub (comp_tied i j)) (fx.support sx).2
    (fy.support sy).2 h' (by omega)
termination_by d.toNat
decreasing_by omega

theorem nonneg {S T : Mask} (l : Rich S) (r : Rich T) (d : ℤ) (x y : Bag)
    (h : Tied d x y) (sx : Supported S x) (sy : Supported T y)
    (hd : 0 ≤ d) : Tight S T x y := by
  by_cases ry : ∀ k, 0 ≤ y k
  · exact positive r d x y h sx sy ry hd
  by_cases rx : ∀ k, x k ≤ 0
  · have a := positive l d (-y) (-x) h.dual (supported_neg sy) (supported_neg sx)
      (fun k => by simpa using rx k) hd
    simpa using a.dual
  push Not at rx ry
  obtain ⟨i, ip⟩ := rx
  obtain ⟨j, jn⟩ := ry
  have jp : x j < 0 := by rw [h.1]; omega
  have yi : 0 < y i := by rw [h.1 i] at ip; omega
  have n : i ≠ j := by intro u; rw [u] at ip; omega
  have fx := fit_diff ip jp
  have fy := fit_diff yi jn
  apply Tight.extend (tile_diff n) sx sy fx fy
  exact nonneg l r (d-0) _ _ (h.sub (show Tied 0 (diff i j) (diff i j) by simp [Tied]))
    (fx.support sx).2 (fy.support sy).2 (by omega)
termination_by (mass x).toNat
decreasing_by
  have u := fx.mass_eq
  rw [diff_mass n] at u
  have := mass_nn (x - diff i j)
  omega

theorem balance_recipe {S T : Mask} {d : ℤ} {x y : Bag}
    (l : Rich S) (r : Rich T) (h : Tied d x y)
    (sx : Supported S x) (sy : Supported T y) : Tight S T x y := by
  rcases le_total 0 d with hd | hd
  · exact nonneg l r d x y h sx sy hd
  have a := nonneg l r (-d) (-x) (-y) h.neg (supported_neg sx) (supported_neg sy)
    (by omega)
  simpa using a.neg

theorem minimum_and_degree {S T : Mask} {d : ℤ} {x y : Bag}
    (l : Rich S) (r : Rich T) (h : Tied d x y)
    (sx : Supported S x) (sy : Supported T y) :
    Cup 6 x y ∧ ∃ k : ℤ, Paid S T k x y ∧
      2*k = max (mass x) (mass y) ∧ ∀ k' : ℤ, Paid S T k' x y → k ≤ k' := by
  obtain ⟨⟨k, paid, e⟩, cup⟩ := balance_recipe l r h sx sy
  refine ⟨cup, k, paid, e, fun k' p => ?_⟩
  have := p.lower
  unfold width at e
  omega

end SpinNorm
end KSFinal
