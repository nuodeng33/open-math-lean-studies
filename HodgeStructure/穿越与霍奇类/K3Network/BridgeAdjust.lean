import Mathlib.Algebra.BigOperators.Ring.Finset
import BridgeMany

namespace KSBridge

open IsLocalRing

variable {R ι : Type*} [CommRing R] [IsLocalRing R] [Fintype ι]

omit [IsLocalRing R] in
theorem unit_prod (f : ι → R) (hf : ∀ i, IsUnit (f i)) :
    IsUnit (∏ i, f i) := by
  classical
  suffices ∀ s : Finset ι, IsUnit (∏ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (hf i).mul ih

theorem adjust (c d x y t : ι → R) {b : R}
    (hc : ∀ i, IsUnit (c i)) (hd : ∀ i, IsUnit (d i))
    (hx : ∀ i, x i ∈ maximalIdeal R) (hy : ∀ i, y i ∈ maximalIdeal R)
    (e : b - (∏ i, c i * d i) = ∑ i, t i * (c i*x i + d i*y i)) :
    ∃ a f : ι → R, (∀ i, IsUnit (a i) ∧ IsUnit (f i) ∧
       a i*x i + f i*y i = c i*x i + d i*y i ∧
        (c i*x i + d i*y i) ∣ (a i*d i - f i*c i)) ∧
       ∃ z : R, IsUnit z ∧ (∏ i, a i*f i) = b*z^2 := by
  have hC : IsUnit (∏ i, c i*d i) := unit_prod _ fun i => (hc i).mul (hd i)
  obtain ⟨k, _, hk⟩ := unit_inverse hC
  obtain ⟨l,r,hl,hr⟩ := many_pairs Finset.univ (fun i => c i*x i) (fun i => d i*y i)
    (fun i => k*t i) (fun i => (maximalIdeal R).mul_mem_left _ (hx i))
    (fun i => (maximalIdeal R).mul_mem_left _ (hy i))
  refine ⟨fun i => l i*c i, fun i => r i*d i,?_,(∏ i, r i),
    unit_prod r (fun i => (hl i).2.1),?_⟩
  · intro i
    obtain ⟨hl₁,hr₁,H,⟨w,hw⟩⟩ := hl i
    refine ⟨hl₁.mul (hc i),hr₁.mul (hd i),?_,w*c i*d i,?_⟩
    · simpa only [mul_assoc] using H
    · calc
        _ = (l i-r i)*c i*d i := by ring
        _ = _ := by rw [hw]; ring
  · have eq : (1 + ∑ i, k*t i * (c i*x i + d i*y i)) =
        1 + k*(b - ∏ i, c i*d i) := by
      rw [e, Finset.mul_sum]
      simp only [mul_assoc]
    calc
      _ = (∏ i, c i*d i) * ∏ i, l i*r i := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [hr, eq]
        calc
          _ = (b*((∏ i, c i*d i)*k) +
            (∏ i, c i*d i)*(1-(∏ i, c i*d i)*k))*(∏ i, r i)^2 := by ring
          _ = _ := by rw [hk]; ring

end KSBridge
