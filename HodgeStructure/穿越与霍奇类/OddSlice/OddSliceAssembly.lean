import OddSliceMoment

/-! Arbitrarily many blocks, including self-incidence and multiple incoming
    terms. J indexes all ambient variables after imposing the chosen lines.
    A pure coefficient may include all terms supported on a paired line. -/

open Finset
open scoped Classical
namespace OddSlice
variable {E I J R : Type*} [Fintype E] [Fintype I] [Fintype J] [CommRing R]

theorem balanced_odd (x : I → R) (e : Equiv.Perm I)
    (hx : ∀ i, x (e i) = -(x i)) (j : ℕ) (hr : (2:R) ≠ 0)
    [IsDomain R] :
    (∑ i, (x i)^(2*j+1)) = 0 := by
  have ho : Odd (2*j+1) := ⟨j,rfl⟩
  have h := Fintype.sum_equiv e (fun i => -(x i ^ (2*j+1)))
    (fun i => x i ^ (2*j+1)) (fun i => by rw [hx,ho.neg_pow])
  rw [sum_neg_distrib] at h
  exact (mul_eq_zero.mp (show (2:R) * (∑ i, (x i)^(2*j+1)) = 0 by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h )).resolve_left hr

theorem paired_bound {F : Type*} [Field F] (x w : I → F) (T : Finset F)
    (h : ∀ t ∈ T, ∃ e : Equiv.Perm I, ∀ i, x (e i) + w (e i) * t = -(x i + w i * t))
    (hr : (2:F) ≠ 0) (mass : ∃ t ∈ frequencies w, signal w t ≠ 0) :
    T.card ≤ 2 * (frequencies w).card + 1 := by
  apply window_bound x w T _ mass
  intro t ht j
  obtain ⟨e,he⟩ := h t ht
  exact balanced_odd (fun i => x i + w i * t) e he j hr

theorem single_charge (a : E → J) (u : E → R) (v : J → R) :
    (∑ j, (∑ e with a e = j, u e) * v j) = ∑ e, u e * v (a e) := by
  calc
    _ = ∑ j, ∑ e with a e = j, u e * v (a e) := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2])
    _ = _ := sum_fiberwise_of_maps_to (fun e (_ : e ∈ univ) => mem_univ (a e)) _

theorem all_charges (a : E → J) (g : E → I → J) (u : E → R)
    (v : E → I → R) (x f : J → R)
    (hf : ∀ j, f j = (∑ e with a e = j, u e) +
      ∑ e, ∑ i with g e i = j, v e i) :
    (∑ j, f j * x j) = ∑ e, ((∑ i, v e i * x (g e i)) + u e * x (a e)) := by
  simp_rw [hf, add_mul]
  rw [sum_add_distrib, single_charge, sum_add_distrib, add_comm]
  simp_rw [sum_mul]
  rw [sum_comm]
  exact congrArg (· + ∑ e, u e * x (a e))
    (sum_congr rfl (fun e _ => by simpa only [sum_mul] using single_charge (g e) (v e) x))

theorem assembled (a : E → J) (g : E → I → J) (c : E → R)
    (s : E → I → R) (x f : J → R) (t : E → R)
    (p : ℕ) (hp : p % 2 = 1) (hi : Fintype.card I + 1 = p)
    (hf : ∀ j, f j = (∑ e with a e = j, (c e)^p) +
      ∑ e, ∑ i with g e i = j, (s e i)^p)
    (ht : ∀ e, t e = -((p:R) * c e * ∏ i, s e i))
    (hh : ∀ e, lowerOdd (append (fun i => s e i * x (g e i)) (c e * x (a e))) p) :
    (∑ j, f j * x j ^ p) + (∑ e, t e * x (a e) * ∏ i, x (g e i)) = 0 := by
  rw [all_charges a g (fun e => c e ^ p) (fun e i => s e i ^ p)
    (fun j => x j ^ p) _ hf, ← sum_add_distrib]
  refine sum_eq_zero fun e _ => ?_
  have h := one_block p hp hi (fun i => s e i * x (g e i)) _ (hh e)
  simp only [mul_pow, prod_mul_distrib] at h
  rw [h, ht]
  ring

end OddSlice
