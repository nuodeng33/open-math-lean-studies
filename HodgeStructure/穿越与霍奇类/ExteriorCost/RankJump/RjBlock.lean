import RjPair

noncomputable section
namespace RankJump
open Submodule Module

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]

theorem from_shell (q : Submodule K B) (p : Submodule K A) (z : A →ₗ[K] A →ₗ[K] B)
    [FiniteDimensional K (A ⧸ p)] {r k l : ℕ} (hr : finrank K (A ⧸ p) ≤ r)
    (hk : 2*r ≤ k) (hl : 2*r ≤ l)
    (prod : ∀ x ∈ p, ∀ y ∈ p, z x y ∈ q)
    (a b : Word ι → A) (v : Word ι → B)
    (mul : ∀ i j, wt i = k → wt j = l → z (a i) (b j) = v (i+j))
    (top : ∀ t ∈ shell ι (k+l) r, v t ∈ q) :
    ∀ x, wt x = k+l → v x ∈ q := by
  classical
  obtain ⟨f,uf,F⟩ := pivots p a (sector ι k)
  obtain ⟨g,ug,G⟩ := pivots p b (sector ι l)
  let bad := (sector ι (k+l)).filter (fun t => v t ∉ q)
  by_contra! hc
  obtain ⟨x,hx,hb⟩ := hc
  have ne : bad.Nonempty :=
    ⟨x,Finset.mem_filter.mpr ⟨mem_sector.mpr hx,hb⟩⟩
  obtain ⟨w,hw,small⟩ := Finset.exists_min_image bad id ne
  obtain ⟨u,no⟩ := Finset.mem_filter.mp hw
  have wt₀ := mem_sector.mp u
  have outside : ¬outskirts r w := fun h => no (top w (mem_shell.mpr ⟨wt₀,h⟩))
  obtain ⟨i,j,ij,wi,wj,fi,gj⟩ := good_split outside wt₀ hk hl f g
    (uf.trans ((Submodule.finrank_le _).trans hr))
    (ug.trans ((Submodule.finrank_le _).trans hr))
  obtain ⟨c,hc,pc⟩ := F i (mem_sector.mpr wi) fi
  obtain ⟨d,hd,pd⟩ := G j (mem_sector.mpr wj) gj
  have prev (s t : Word ι) (hs : wt s = k) (ht : wt t = l) (g : s+t < i+j) :
      z (a s) (b t) ∈ q := by
    rw [mul _ _ hs ht]
    by_contra bad'
    exact (not_le_of_gt (show s+t < w by rwa [ij]))
      (small (s+t) (Finset.mem_filter.mpr
        ⟨mem_sector.mpr (by rw [add_wt,hs,ht]),bad'⟩))
  apply no
  rw [ij,← mul i j wi wj]
  apply pair q p z prod a b _ _ hc hd pc pd
  · exact fun x hx h => prev x j (mem_sector.mp hx) wj (add_lt_add_left h j)
  · exact fun y hy h => prev i y wi (mem_sector.mp hy) (add_lt_add_right h i)
  · exact fun x hx e y hy h =>
      prev x y (mem_sector.mp hx) (mem_sector.mp hy) (add_lt_add_of_lt_of_le e h.le)

end RankJump
