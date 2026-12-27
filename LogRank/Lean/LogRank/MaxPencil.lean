module

public import LogRank.SpaceCalculus

/-!
A maximal-rank member of a real matrix pencil annihilates the
kernel-to-cokernel block of every perturbation. Here the pencil is
multiplication by a function, modulo a previously generated space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ProductGrowth

open Module Submodule Filter Topology
variable {X : Type} [Fintype X] {n : ℕ}

theorem independent_perturb (b c : Fin n → X → ℝ) (w : X → ℝ)
    (hb : LinearIndependent ℝ b) (hw : w ∉ span ℝ (Set.range b)) :
    ∃ t : ℝ, t ≠ 0 ∧ LinearIndependent ℝ
      (Fin.cons w (fun i => b i + t • c i) : Fin (n+1) → X → ℝ) := by
  let L (t : ℝ) : Fin (n+1) → X → ℝ := Fin.cons w fun i => b i + t • c i
  have hc : Continuous L := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => exact continuous_const
    | succ j =>
      change Continuous fun t : ℝ => b j + t • c j
      exact continuous_const.add (continuous_id.smul continuous_const)
  have hi : LinearIndependent ℝ (L 0) := by
    have he : L 0 = Fin.cons w b := by
      funext j
      cases j using Fin.cases <;> simp [L]
    rw [he]
    exact hb.finCons hw
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), LinearIndependent ℝ (L t) :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hc.tendsto 0).eventually hi.eventually)
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and he).exists

def scaledSpace (u : X → ℝ) (S : Space X) := S.map (LinearMap.mulLeft ℝ u)

omit [Fintype X] in
theorem scaled_mem {u s : X → ℝ} {S : Space X} (hs : s ∈ S) :
    u * s ∈ scaledSpace u S := ⟨s,hs,rfl⟩

omit [Fintype X] in
theorem scaled_in {v : X → ℝ} {U S : Space X} (hv : v ∈ U) :
    scaledSpace v S ≤ U * S := by
  rintro _ ⟨s,hs,rfl⟩
  exact Submodule.mul_mem_mul hv hs

theorem maximal_pencil {U A S : Space X} {u : X → ℝ} (hu : u ∈ U)
    (hm : ∀ v ∈ U, dim (A ⊔ scaledSpace v S) ≤ dim (A ⊔ scaledSpace u S)) :
    U * (S ⊓ A.comap (LinearMap.mulLeft ℝ u)) ≤ A ⊔ scaledSpace u S := by
  classical
  let V := A ⊔ scaledSpace u S
  let b := V.subtype ∘ finBasis ℝ V
  have hb : LinearIndependent ℝ b := (finBasis ℝ V).linearIndependent.map'
    V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hb' (i) : ∃ a ∈ A, ∃ s ∈ S, a + u * s = b i := by
    obtain ⟨a,ha,_,⟨s,hs,rfl⟩,he⟩ :=
      Submodule.mem_sup.mp (show b i ∈ V from ((finBasis ℝ V) i).property)
    exact ⟨a,ha,s,hs,he⟩
  choose a ha w hw he using hb'
  apply Submodule.mul_le.mpr
  intro v hv s hs
  by_contra hn
  have hout : v*s ∉ span ℝ (Set.range b) := by
    rw [show span ℝ (Set.range b) = V from basis_span V]
    exact hn
  obtain ⟨t,ht,hi⟩ := independent_perturb b (fun i => v * w i) (v*s) hb hout
  let f := u + t • v
  let B := A ⊔ scaledSpace f S
  have hz : v*s ∈ B := by
    have h₁ : f*s ∈ B := le_sup_right (a := A) (scaled_mem hs.1)
    have h₂ : u*s ∈ B := (le_sup_left : A ≤ B) hs.2
    have h := B.sub_mem h₁ h₂
    rw [show f*s - u*s = t • (v*s) by rw [show f = u + t • v from rfl,add_mul,
      smul_mul_assoc,add_sub_cancel_left]] at h
    simpa only [inv_smul_smul₀ ht] using B.smul_mem t⁻¹ h
  let z := (Fin.cons (v*s) (fun i => b i + t • (v*w i)) :
    Fin (finrank ℝ V + 1) → X → ℝ)
  have hz' : span ℝ (Set.range z) ≤ B := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact hz
    | succ i =>
      change b i + t • (v*w i) ∈ B
      rw [← he,add_assoc,← smul_mul_assoc,← add_mul]
      exact Submodule.add_mem _ ((le_sup_left : A ≤ B) (ha i))
        ((le_sup_right : scaledSpace f S ≤ B) (scaled_mem (hw i)))
  have hdim : finrank ℝ V + 1 ≤ dim B := by
    apply le_trans _ (ProductGrowth.mono hz')
    unfold dim
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  exact Nat.not_succ_le_self _ (hdim.trans (hm f (U.add_mem hu (U.smul_mem _ hv))))

end LogRank.ProductGrowth
