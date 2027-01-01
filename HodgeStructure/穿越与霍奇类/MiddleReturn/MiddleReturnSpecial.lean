import MiddleReturnKernel

namespace MiddleReturn

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem pencil_at {A B : Module.End K V} (h : IsUnit A) (x : K)
    (hx : x ≠ 0) (hs : x⁻¹ ∉ spectrum K (-((↑h.unit⁻¹ : Module.End K V) * B))) :
    IsUnit (A + x • B) := by
  have hi := spectrum.notMem_iff.mp hs
  rw [sub_neg_eq_add] at hi
  have hmul := h.mul (((isUnit_iff_ne_zero.mpr hx).map
    (algebraMap K (Module.End K V))).mul hi)
  rw [mul_add, ← map_mul,mul_inv_cancel₀ hx,map_one,mul_add,mul_one,
      ← Algebra.smul_def,mul_smul_comm, ← mul_assoc] at hmul
  have hc : A * (↑h.unit⁻¹ : Module.End K V) = 1 := h.unit.val_inv
  rwa [hc,one_mul] at hmul

theorem pencil_exceptions [FiniteDimensional K V] {A : Module.End K V} (h : IsUnit A)
    (B : Module.End K V) : Set.Finite {x : K | ¬IsUnit (A + x • B)} := by
  have hh := Module.End.finite_spectrum (-((↑h.unit⁻¹ : Module.End K V) * B))
  refine ((hh.image (fun x : K => x⁻¹)).insert 0).subset ?_
  intro t ht
  by_cases h0 : t = 0
  · exact Or.inl h0
  · right
    refine ⟨t⁻¹, ?_, inv_inv t⟩
    exact Classical.byContradiction fun hn => ht (pencil_at h t h0 hn)

end MiddleReturn
