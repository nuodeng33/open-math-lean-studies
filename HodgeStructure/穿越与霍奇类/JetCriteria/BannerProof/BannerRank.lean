import BannerFlip
namespace BannerRank
open BannerFlip

variable {M : Type*} [AddCommGroup M]

theorem three (twice : ∀ a : M, a+a=0 → a=0)
    {x y z : M} (xy : x+y=0) (xz : x+z=0) (yz : y+z=0) :
    x = 0 := by
  have ye := add_left_cancel (xy.trans xz.symm)
  rw [ye] at yz
  have hz := twice z yz
  simpa [hz] using xz

variable {G I : Type*} [Group G] [DecidableEq I]
    (d : Signs G I)

theorem eliminate (g : G) {a b : I} (h : d.swaps g a b) (hne : a≠b)
    (rich : ∀ i : I, ∃ j k, i≠j ∧ j≠k ∧ i≠k)
    (twice : ∀ a : M, a+a=0 → a=0)
    (v : I → M)
    (relation : ∀ i j r, i≠j → d.swaps r i j → d.elliptic r=false → v i + v j = 0) :
    ∀ i, v i=0 := by
  intro i
  obtain ⟨j,k,ij,jk,ik⟩ := rich i
  obtain ⟨x,px,fx⟩ := d.joint g h hne ik jk
  obtain ⟨y,py,fy⟩ := d.joint g h hne ij jk.symm
  obtain ⟨z,pz,fz⟩ := d.joint g h hne ij.symm ik.symm
  exact three twice (relation i j x ij px fx)
    (relation i k y ik py fy) (relation j k z jk pz fz)

end BannerRank