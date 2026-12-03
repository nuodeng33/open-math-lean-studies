import Mathlib.Tactic

namespace MF25.TrigonalBoundaryLengths
variable {R : Type*} [CommRing R]

/-- At a point common to the special multiply matrix, three factors of the
maximal ideal suffice even for a nonreduced cubic special fibre. -/
theorem six_triples (I : Ideal R) (a b c d e f g h i : R)
    (ha : a∈I) (hb : b∈I) (hc : c∈I)
    (hd : d∈I) (he : e∈I) (hf : f∈I)
    (hg : g∈I) (hh : h∈I) (hi : i∈I) :
    a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h ∈ I^3 := by
  have triple {x y z : R} (hx : x∈I) (hy : y∈I) (hz : z∈I) : x*y*z ∈ I^3 := by
    have hxy : x*y ∈ I*I := Ideal.mul_mem_mul hx hy
    have hxyz : x*y*z ∈ (I*I)*I := Ideal.mul_mem_mul hxy hz
    simpa [pow_succ] using hxyz
  apply sub_mem
  · apply sub_mem
    · apply sub_mem
      · exact add_mem (add_mem (triple ha he hi) (triple hb hf hg)) (triple hc hd hh)
      · exact triple hc he hg
    · exact triple hb hd hi
  · exact triple ha hf hh

theorem boundary_sum :
    2*(6*3)+3*3+3*3+3*3=63 ∧ 891-468-144-18-63=198 := by decide

#print axioms six_triples
#print axioms boundary_sum
end MF25.TrigonalBoundaryLengths
