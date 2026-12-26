module

public import TensorFrontiers.TR10.HighDegree.Directions

/-! Extending the frozen span one slot at a time by multilinearity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

/-- Input restricted to vary only in a listed set of slots. -/
def Varies (x y : Config d n) (I : Finset (Fin d)) : Prop :=
  ∀ i, i ∉ I → y i = x i

def image (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) : Plane r :=
  Submodule.span ℂ {v | ∃ y, Varies x y I ∧ m y = v}

variable {m : Family d n r} {x y : Config d n} {I J : Finset (Fin d)} {P : Plane r}

theorem Varies.refl (x : Config d n) (I : Finset (Fin d)) : Varies x x I :=
  fun _ _ => rfl

theorem Varies.update {i : Fin d} (h : Varies x y I) (hi : i ∈ I) (a : Space n) :
    Varies x (Function.update y i a) I := by
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hj hi), h j hj]

theorem image_mem (h : Varies x y I) : m y ∈ image m x I :=
  Submodule.subset_span ⟨y, h, rfl⟩

theorem image_le (h : ∀ y, Varies x y I → m y ∈ P) : image m x I ≤ P := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

theorem linear_extend (L : Space n →ₗ[ℂ] Space r) (z : Space n)
    (h : ∀ᶠ v in 𝓝 z, L v ∈ P) (u : Space n) : L u ∈ P := by
  have hz := h.self_of_nhds
  have ht : Tendsto (fun t : ℂ => z + t • u) (𝓝[≠] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℂ => z + t • u) := by fun_prop
    simpa using (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
  obtain ⟨t, htv, ht0⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hn : t ≠ 0 := ht0
  change L (z + t • u) ∈ P at htv
  rw [map_add, map_smul] at htv
  have ha := P.smul_mem t⁻¹ (P.sub_mem htv hz)
  rwa [add_sub_cancel_left, inv_smul_smul₀ hn] at ha

theorem extend_near {i : Fin d} (hi : i ∉ I) (u : Space n)
    (h : ∀ᶠ z in 𝓝 x, Varies x z I → m (Function.update z i u) ∈ P)
    (hy : Varies x y I) : m (Function.update y i u) ∈ P := by
  have hprop (S : Finset (Fin d)) (hSI : S ⊆ I) :
      ∀ᶠ z in 𝓝 x, Varies x z I → ∀ w, Varies z w S → m (Function.update w i u) ∈ P := by
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [h] with z hz
      intro hz' w hw
      have e : w = z := funext fun j => hw j (by simp)
      rw [e]
      exact hz hz'
    | @insert j S hj ih =>
      have hjI := hSI (mem_insert_self j S)
      have hji : j ≠ i := fun he => hi (he ▸ hjI)
      have he := ih (fun k hk => hSI (mem_insert_of_mem hk))
      filter_upwards [eventually_eventually_nhds.mpr he] with z hz
      intro hz' w hw
      let L := m.toLinearMap (Function.update w i u) j
      have ha : ∀ᶠ v in 𝓝 (z j), L v ∈ P := by
        have hc : Continuous (fun v : Space n => Function.update z j v) :=
          continuous_const.update _ continuous_id
        have ht := hc.tendsto (z j)
        rw [Function.update_eq_self] at ht
        filter_upwards [ht.eventually hz] with v hv
        rw [show L v = m (Function.update (Function.update w j v) i u) from
          congrArg m (Function.update_comm hji.symm _ _ _)]
        apply hv (hz'.update hjI v)
        intro l hl
        by_cases hlj : l = j
        · simp [hlj]
        rw [Function.update_of_ne hlj, Function.update_of_ne hlj]
        exact hw l (by simp [hlj, hl])
      have hb := linear_extend L (z j) ha (w j)
      change m (Function.update (Function.update w i u) j (w j)) ∈ P at hb
      rwa [Function.update_comm hji.symm, Function.update_eq_self] at hb
  exact (hprop I le_rfl).self_of_nhds (Varies.refl _ _) y hy

theorem Large.enlarge (h : Large m x I) (hm : Continuous m) {i : Fin d} (hi : i ∉ I)
    (hP : image m x I ≤ P) : image m x (insert i I) ≤ P := by
  apply image_le
  intro y hy
  have hy' : Varies x (Function.update y i (x i)) I := by
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    rw [Function.update_of_ne hji]
    exact hy j (by simp [hji, hj])
  have he : ∀ᶠ z in 𝓝 x, Varies x z I → m (Function.update z i (y i)) ∈ P := by
    filter_upwards [h.near hm] with z hz
    intro hv
    have hd : dirs m z I ≤ image m x I :=
      dirs_le (image_mem hv) fun _ hj v => image_mem (hv.update hj v)
    exact hP (hd (hz.update_mem _ _))
  have hu := extend_near hi _ he hy'
  rwa [Function.update_idem, Function.update_eq_self] at hu

theorem Large.spans (h : Large m x I) (hm : Continuous m)
    (hs : Submodule.span ℂ (Set.range m) = ⊤) : image m x I = ⊤ := by
  have step (S : Finset (Fin d)) : image m x (S ∪ I) ≤ image m x I := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S _ ih =>
      rw [Finset.insert_union]
      by_cases hi : i ∈ S ∪ I
      · rw [Finset.insert_eq_of_mem hi]
        exact ih
      exact (h.mono subset_union_right).enlarge hm hi ih
  have hu := step univ
  rw [Finset.union_eq_left.mpr (subset_univ I)] at hu
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  exact hu (image_mem fun j hj => False.elim (hj (mem_univ j)))

theorem image_induction (h : image m x I = ⊤) (hp : ∀ y, Varies x y I → m y ∈ P) :
    P = ⊤ := top_unique (h ▸ image_le hp : ⊤ ≤ P)

end TensorFrontiers.TR10.HighDegree
