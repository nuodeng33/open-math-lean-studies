import SphereGlueMatrix

/-! Each projector vanishes on the other centers even before reduction. -/
noncomputable section
namespace SphereGlue

variable {R I : Type*} [CommRing R] [Fintype I]
  {J : Ideal R} {L : I → Ideal R} {b : I → R}

omit [Fintype I] in
theorem off_center (hle : ∀ i, J ≤ L i)
    (hs : ∀ i, ∀ x ∈ L i, b i * x ∈ J)
    {i j : I} (h : IsCoprime (L i) (L j)) :
    b i ∈ L j := by
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp h
  have hsum := (L j).add_mem (hle j (hs i u hu)) ((L j).mul_mem_left (b i) hv)
  rw [← mul_add, huv, mul_one] at hsum
  exact hsum

theorem selection (hp : Pairwise (fun i j => IsCoprime (L i) (L j)))
    (hle : ∀ i, J ≤ L i)
    (h1 : ∀ i, b i - 1 ∈ L i)
    (hs : ∀ i, ∀ x ∈ L i, b i * x ∈ J)
    (w : I → R) (i : I) :
    (∑ j, b j * w j) - w i ∈ L i := by
  apply Ideal.Quotient.eq.mp
  rw [map_sum, Fintype.sum_eq_single i]
  · rw [map_mul, Ideal.Quotient.eq.mpr (h1 i), map_one, one_mul]
  · intro j hj
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (off_center hle hs (hp hj)), zero_mul]

theorem kernel_iff (hp : Pairwise (fun i j => IsCoprime (L i) (L j)))
    (hle : ∀ i, J ≤ L i)
    (h1 : ∀ i, b i - 1 ∈ L i)
    (hs : ∀ i, ∀ x ∈ L i, b i * x ∈ J)
    (w : I → R) (x : R) :
    (∑ j, b j * w j) * x ∈ J ↔ ∀ i, w i * x ∈ L i := by
  constructor
  · intro hx i
    have hu := (L i).mul_mem_right x (selection hp hle h1 hs w i)
    rw [sub_mul] at hu
    simpa using (L i).sub_mem (hle i hx) hu
  · intro hx
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    exact hs i _ (hx i)

theorem idempotent (hp : Pairwise (fun i j => IsCoprime (L i) (L j)))
    (hle : ∀ i, J ≤ L i)
    (h1 : ∀ i, b i - 1 ∈ L i)
    (hs : ∀ i, ∀ x ∈ L i, b i * x ∈ J)
    (w : I → R) (hw : ∀ i, w i * (1 - w i) ∈ L i) :
    (∑ j, b j * w j) * (1 - ∑ j, b j * w j) ∈ J := by
  rw [kernel_iff hp hle h1 hs]
  intro i
  have hu := (L i).mul_mem_left (w i) (selection hp hle h1 hs w i)
  have hv := (L i).sub_mem (hw i) hu
  rwa [← mul_sub, sub_sub_sub_cancel_right] at hv

end SphereGlue
