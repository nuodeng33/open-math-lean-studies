module

public import RankCompetition.NR01.GaleCluster

/-!
Any support containing representatives of arbitrarily small relative cost arbitrarily late in the perturbation contains a nonzero limiting representative. No label outside this support can appear in the limit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {S : Finset (Fin 9)} {A : ℕ → E ≃ₗ[ℝ] E} {t : ℕ → ℝ}

theorem frequent_limit
    (hA : ∀ y, Tendsto (fun m => A m y) atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝 0))
    (hs : ∃ᶠ m in atTop, Sample V u v S (A m) (t m)) :
    Shadowed V v S := by
  choose r hr hh using frequently_atTop.mp hs
  choose f hV hf hp hS he using fun i => (hh i).unit
  have hR : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨a,ha,φ,hφ,hl⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hf
  have hk := hR.comp hφ.tendsto_atTop
  have hmov := varies (A:=fun i => A (r (φ i))) (f:=f ∘ φ)
    (fun z => (hA z).comp hk) hl
  refine ⟨a,V.isClosed_of_finiteDimensional.mem_of_tendsto hl
    (Eventually.of_forall fun i => hV (φ i)),?_,?_,?_,?_⟩
  · rintro rfl
    simp at ha
  · intro i
    exact ge_of_tendsto' (tendsto_pi_nhds.mp hmov i) (fun m => hp (φ m) i)
  · intro i hi
    by_contra hx
    have hz (k) : A (r (φ k)) (f (φ k)) i = 0 :=
      not_not.mp fun hy => hx (hS (φ k) (mem_support.mpr hy))
    have ht' : Tendsto (fun k => A (r (φ k)) (f (φ k)) i) atTop (𝓝 0) := by
      simp only [hz]
      exact tendsto_const_nhds
    exact mem_support.mp hi (tendsto_nhds_unique (tendsto_pi_nhds.mp hmov i) ht')
  have h₁ := tends_weight (x:=u) tendsto_const_nhds hl
  have h₂ := tends_weight (x:=v) tendsto_const_nhds hl
  simpa only [zero_mul] using le_of_tendsto_of_tendsto' h₂ ((ht.comp hk).mul h₁)
    (fun m => he (φ m))

theorem eventual_transfer (V : Submodule ℝ E) (u v : E)
    (hA : ∀ y, Tendsto (fun m => A m y) atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ∀ S, Sample V u v S (A m) (t m) → Shadowed V v S := by
  rw [eventually_all]
  intro S
  by_cases h : Shadowed V v S
  · exact Eventually.of_forall fun _ _ => h
  have hs : ¬∃ᶠ m in atTop, Sample V u v S (A m) (t m) := fun he =>
    h (frequent_limit hA ht he)
  exact (not_frequently.mp hs).mono fun _ hn he => False.elim (hn he)

end RankCompetition.NR01.Gale.Flag
