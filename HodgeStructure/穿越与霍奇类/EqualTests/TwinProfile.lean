import TwinTables

namespace LocalArity
open Finset Polynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {ι : Type}

def inputs (z : ι → R) := Ideal.span (Set.range z)

theorem input_neg [Fintype ι] (z : ι → R) : inputs (opposite z) = inputs z := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_|i,rfl⟩
    · exact (Ideal.neg_mem_iff _).mpr ((inputs z).sum_mem fun i _ =>
        Ideal.subset_span ⟨i,rfl⟩)
    · exact Ideal.subset_span ⟨i,rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨some i,rfl⟩

theorem power_inputs (x y : R) (d : ℕ) : inputs (powers x y d) = pair x y ^ d := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact power_part x y (Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt))
  · intro a ha
    rw [←one_mul a]
    apply expand_pair ha
    intro i j he
    rw [one_mul]
    apply Ideal.subset_span
    exact ⟨⟨j,by omega⟩,show x^(d-j)*y^j = _ by rw [show d-j=i by omega]⟩

theorem ground (p q k d : ℕ) (b : Bool) (c : ℤ[X]) :
    inputs (opposite (scheme p q k d b c)) =
      pair (axis q^(k+1)) (raw (axis q) (p:ℤ[X]) k b) ^ d := by
  rw [input_neg]
  unfold scheme
  rw [power_inputs,shear_pair]

theorem map_pair (f : R →+* S) (x y : R) :
    (pair x y).map f = pair (f x) (f y) := by
  simp only [pair,Ideal.map_sup,Ideal.map_span,Set.image_singleton]

theorem tested (p q k : ℕ) (f : ℤ[X] →+* S)
    (h : ∀ x y : S, x ∣ y ∨ y ∣ x) :
    (evenBox (axis q) (p:ℤ[X]) k).map f = (bentBox (axis q) (p:ℤ[X]) k).map f := by
  unfold evenBox bentBox
  rw [map_pair,map_pair,map_pow,map_pow,map_mul,map_sub,map_pow]
  exact comparable (h _ _) _

theorem same_tests (p q k d : ℕ) (c e : ℤ[X]) (f : ℤ[X] →+* S)
    (h : ∀ x y : S, x ∣ y ∨ y ∣ x) :
    (inputs (opposite (scheme p q k d false c))).map f =
    (inputs (opposite (scheme p q k d true e))).map f := by
  rw [ground,ground,Ideal.map_pow,Ideal.map_pow]
  exact congrArg (fun I : Ideal S => I^d) (tested p q k f h)

end
end LocalArity
