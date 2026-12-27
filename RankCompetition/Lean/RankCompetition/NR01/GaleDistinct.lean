module

public import RankCompetition.NR01.GalePresent

/-!
No mark can represent two different original labels once the perturbation is small. A common minimizer would yield a nonzero ray exposed by both costs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {n : ℕ} [NeZero n] (p : Pair n 9) (hn : 3 ≤ n)
  {S : Finset (Fin 9)} {j k : Fin n}

omit [NeZero n] in
theorem cost_nonneg (i : Fin n) (hx : ∀ t, 0 ≤ x t) :
    0 ≤ weight (activeCost p i) x := by
  rw [activeCost_apply]
  exact sum_nonneg fun t _ => p.image_nn hx t

include hn

theorem no_repeat
    (hs : Shadowed p.space (activeCost p j + activeCost p k) S) : j = k := by
  obtain ⟨x,hx,hne,hp,_,ht⟩ := hs
  rw [dot_swap,map_add,dot_swap x,dot_swap x] at ht
  have ha := ray_eq p j hn hx hp (by linarith [cost_nonneg p k hp])
  have hb := ray_eq p k hn hx hp (by linarith [cost_nonneg p j hp])
  have hm : p.mass x ≠ 0 := by
    rintro he
    rw [he,zero_smul] at ha
    exact hne (p.nonnegative_kernel hp ha)
  have he : Gon.column j = Gon.column k := by
    have := congrArg (fun z : Fin n → ℝ => (p.mass x)⁻¹ • z) (ha.symm.trans hb)
    simpa only [inv_smul_smul₀ hm] using this
  apply Gon.root_inj n
  rw [← Gon.point_column hn j,he,Gon.point_column hn]

variable {A B : ℕ → E ≃ₗ[ℝ] E}

theorem separated
    (hA : ∀ z, Tendsto (fun m => A m z) atTop (𝓝 z))
    (t : Fin n → ℕ → ℝ) (ht : ∀ j, Tendsto (t j) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Dual (A m) (B m) → ∀ j k : Fin n, ∀ z ∈ p.space.map (A m).toLinearMap,
      (∀ i, 0 ≤ z i) → weight (B m p.flip.base) z = 1 →
      weight (B m (activeCost p j)) z ≤ t j m →
      weight (B m (activeCost p k)) z ≤ t k m → j = k := by
  have he : ∀ᶠ m in atTop, ∀ j k S, Sample p.space p.flip.base
      (activeCost p j + activeCost p k) S (A m) (t j m + t k m) → j = k := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro k
    have hl : Tendsto (fun m => t j m + t k m) atTop (𝓝 0) := by
      simpa only [add_zero] using (ht j).add (ht k)
    filter_upwards [eventual_transfer p.space p.flip.base
      (activeCost p j + activeCost p k) hA hl] with m H S hs
    exact no_repeat p hn (H S hs)
  filter_upwards [he] with m hm hAB j k z hz hp hw hj hk
  obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hz
  change A m x = z at he
  subst z
  rw [hAB.symm] at hw hj hk
  refine hm j k univ ⟨x,hx,?_,hp,subset_univ _,?_⟩
  · rintro rfl
    rw [map_zero] at hw
    exact zero_ne_one hw
  rw [hw,mul_one,dot_swap,map_add,dot_swap x,dot_swap x]
  exact add_le_add hj hk

end RankCompetition.NR01.Gale.Flag
