import Mathlib.GroupTheory.Perm.Basic

namespace BannerPairs
variable {G I : Type*} [Group G]

structure Basis (G I : Type*) [Group G] where
  move : G →* Equiv.Perm I
  center : I
  trans : ∀ a b, ∃ g, move g a = b
  tail : ∀ a b, a ≠ center → b ≠ center → ∃ g, move g center = center ∧ move g a = b

namespace Basis
variable (d : Basis G I)

theorem pullOne {a b : I} (h : a ≠ b) :
    ∃ g, d.move g a = d.center ∧ d.move g b ≠ d.center := by
  obtain ⟨g,e⟩ := d.trans a d.center
  exact ⟨g,e,fun hb => h ((d.move g).injective (e.trans hb.symm))⟩

theorem pullTwo {a b i j : I} (h : a ≠ b) (hi : i ≠ j) :
    ∃ g, d.move g a = i ∧ d.move g b = j := by
  obtain ⟨x,hx,xb⟩ := d.pullOne h
  obtain ⟨y,hy,yj⟩ := d.pullOne hi
  obtain ⟨z,hz,hz'⟩ := d.tail _ _ xb yj
  refine ⟨y⁻¹ * z * x,?_,?_⟩
  · simp only [map_mul,map_inv,Equiv.Perm.mul_apply,hx,hz]
    exact (d.move y).symm_apply_eq.mpr hy.symm
  · simp only [map_mul,map_inv,Equiv.Perm.mul_apply,hz']
    exact (d.move y).symm_apply_apply _

end Basis
end BannerPairs