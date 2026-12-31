import MovingPair

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

variable [DecidableEq N]

def spread (J : Finset I) (a b : J → N) :
    (J → Pair N) →ₗ[ℂ] Blocks I N := by
  classical
  exact { toFun u i := if hi : i ∈ J then
            columns (a ⟨i,hi⟩) (b ⟨i,hi⟩) (u ⟨i,hi⟩) else 0
          map_add' u v := by
            funext i
            simp only [Pi.add_apply]
            split <;> simp
          map_smul' c v := by
            funext i
            simp only [Pi.smul_apply,RingHom.id_apply]
            split <;> simp }

omit [Fintype I] [Fintype N] in
theorem spread_val (J : Finset I) (a b : J → N) (u : J → Pair N) (i : J) :
    spread J a b u i=columns (a i) (b i) (u i) := by
  simp [spread]

omit [Fintype I] in
theorem spread_zero (J : Finset I) (M : Blocks I N)
    (hm : ∀ i : J, M i+(M i)ᵀ=0) (a b : J → N)
    (hp : ∀ i : J, M i (a i) (b i) ≠0) (u : J → Pair N)
    (hu : test (spread J a b u) M=0)
    (hz : ∀ i : J, (u i).2 (b i)=0) : u=0 := by
  funext i
  have hw := congrFun hu i.val
  rw [test_val,spread_val] at hw
  exact pair_pivot (hm i) (hp i) _ hw (hz i)

omit [Fintype I] in
theorem spread_rank (J : Finset I) (M : Blocks I N)
    (hm : ∀ i : J, M i+(M i)ᵀ=0) (a b : J → N)
    (hp : ∀ i : J, M i (a i) (b i) ≠0) :
    J.card*(2*Fintype.card N-1) ≤
      finrank ℂ ((test.flip M).comp (spread J a b)).range := by
  let L := (test.flip M).comp (spread J a b)
  let π : L.ker →ₗ[ℂ] (J → ℂ) :=
    { toFun x i := (x.val i).2 (b i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hinj : Function.Injective π := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    apply Subtype.ext
    exact spread_zero J M hm a b hp x.val x.property fun i => congrFun hx i
  have hc := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi,Fintype.card_coe] at hc
  have hd := L.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hd
  simp only [Pair,finrank_prod,finrank_pi,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul] at hd
  rw [Nat.mul_sub,Nat.mul_one,two_mul,Nat.mul_add]
  exact Nat.sub_le_iff_le_add.mpr (by rw [← Nat.mul_add,←hd]; exact Nat.add_le_add_left hc _)

theorem orbit_floor (J : Finset I) (M : Blocks I N)
    (hm : ∀ i : J, M i+(M i)ᵀ=0) (hn : ∀ i : J, M i≠0) :
    J.card*(2*Fintype.card N-1) ≤ finrank ℂ (test.flip M).range := by
  choose a b hp using fun i : J => nonzero_entry (M i) (hn i)
  exact (spread_rank J M hm a b hp).trans (Submodule.finrank_mono
    (LinearMap.range_comp_le_range _ _))

end MovingSource
