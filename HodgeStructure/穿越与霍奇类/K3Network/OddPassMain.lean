import OddPassFill

namespace KSOdd

variable {R ι : Type*} [CommRing R] [Fintype ι]

theorem sufficient {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x y : ι → R} (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hz : (∑ i, (x i+y i)) = 0)
    {u : R} (hu : IsUnit u) (ok : Test x y u) : Solve I x y u := by
  obtain ⟨H,s,hH,hs⟩ := ok
  let b := Adjust x H
  have hb : ∀ i, One I (b i) := near_adjust hx H
  have hw : IsUnit (u * ∏ i, b i) :=
    hu.mul (IsUnit.prod_univ_iff.mpr fun i => scale hi (hb i))
  obtain ⟨l,hl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
  obtain ⟨c,d,hcd,he⟩ := fill hi (a:=fun i => b i*x i)
    (fun i => I.mul_mem_left _ (hx i)) hy l Finset.univ hw
  refine ⟨fun i => c i*b i, d,?_,?_,s*∏ i,d i,?_⟩
  · intro i
    obtain ⟨hc,hd,_⟩ := hcd i (Finset.mem_univ i)
    exact ⟨merge hc (hb i),hd⟩
  · refine Eq.trans (Finset.sum_congr rfl ?_) (sum_adjust hH hz)
    intro i hi'
    rw [mul_assoc]
    exact (hcd i hi').2.2
  have hs' : u * (∏ i,b i) + (∑ j,l j*(b j*x j+y j)) = s^2 := by
    unfold b
    rw [hl]
    ring
  rw [mul_pow,← hs',← he,mul_assoc,← Finset.prod_mul_distrib]
  exact congrArg (u * ·) (Finset.prod_congr rfl fun i _ => by ring)

/-- Odd positions alone suffice before taking the fixed paired cut. -/
theorem one_pass {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x y : ι → R} (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (hz : (∑ i, (x i+y i)) = 0)
    (reg : RegularCuts I x y) {u : R} (hu : IsUnit u) :
    Solve I x y u ↔ Test x y u :=
  ⟨necessary hi hx hz reg, sufficient hi hx hy hz hu⟩

end KSOdd
