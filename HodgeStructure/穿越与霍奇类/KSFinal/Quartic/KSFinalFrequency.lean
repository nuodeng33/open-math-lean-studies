import KSFinalTypes

namespace KSFinal
noncomputable section
namespace Quartic


namespace Frequency
variable {X : Type*} [AddCommGroup X] [Module ℚ X]

def offset (F : Module.End ℚ X) (a : ℚ) := F - a • (1 : Module.End ℚ X)

theorem offset_val (F : Module.End ℚ X) (a : ℚ) (x : X) :
    offset F a x = F x-a • x := rfl

theorem separate (F : Module.End ℚ X) (R : Submodule ℚ X) (hR : ∀ x∈R, F x ∈ R)
    (u v : X) (a b c e : ℚ)
    (hu : offset F a (offset F a u) = b • u)
    (hv : offset F c (offset F c v) = e • v)
    (hn : 0≤b+e) (hne : 2*(b+e)<(a-c)^2) (h : u+v∈R) : u∈R := by
  let m := (a-c)^2+b-e
  let n := 2*(a-c)
  have hδ : m^2-n^2*b ≠ 0 := by
    by_cases h0 : a=c
    · subst a
      have hlt : b+e<0 := by linarith
      exact (not_le_of_gt hlt hn).elim
    have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h0)) (sub_pos.mpr hne)
    apply ne_of_gt
    unfold m n
    linarith [sq_nonneg (b-e)]
  have closed (x : X) (hx : x∈R) (z : ℚ) : offset F z x∈R :=
    R.sub_mem (hR x hx) (R.smul_mem z hx)
  have hm : m • u + n • offset F a u ∈ R := by
    have h1 := R.sub_mem (closed _ (closed _ h c) c) (R.smul_mem e h)
    have he : offset F c (offset F c (u+v)) - e • (u+v) =
        m • u + n • offset F a u := by
      rw [map_add,map_add,hv]
      have h2 (x) : offset F c x = offset F a x + (a-c) • x := by
        rw [offset_val,offset_val]
        module
      rw [h2,h2 u,map_add,map_smul,hu]
      unfold m n
      module
    rwa [he] at h1
  have hh := closed _ hm a
  rw [map_add,map_smul,map_smul,hu] at hh
  have ht := R.sub_mem (R.smul_mem m hm) (R.smul_mem n hh)
  have he : m • (m • u + n • offset F a u) -
      n • (m • offset F a u + n • b • u) = (m^2-n^2*b) • u := by module
  rw [he] at ht
  have hh' := R.smul_mem (m^2-n^2*b)⁻¹ ht
  rw [inv_smul_smul₀ hδ] at hh'
  exact hh'

end Frequency

end Quartic
end
end KSFinal
