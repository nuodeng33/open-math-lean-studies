module

public import LogRank.LawRank

/-!
The negative alternative persists when every diffuse pair of
marginals is prescribed after seeing the full table. For the
converse, one coupling of the uniform laws suffices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open Unified LogRank.Positive Dilute

def Obstructions (t : ℕ) : Prop :=
  ∀ A p : ℕ, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (g : I → I → Bool) (H k : ℕ),
    let s := (bitMatrix g).rank
    quota A p s ≤ H ∧ H^8 ≤ s ∧ height s ^ t ≤ k ^ (t+1) ∧
      Function.swap g = g ∧ Guard g H ∧ Universal g (2^k) s ∧ Joint g H ∧ Lists g H k ∧
      ∀ (u v : I → ℝ), Prior u (base H) → Prior v (base H) →
        ∃ w, Law g H u v (factor H) w ∧ Heavy g H w

def UniformLaws : Prop :=
  ∀ A p : ℕ, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → I → Bool)
    (w : I → I → ℝ) (H : ℕ),
    quota A p (bitMatrix g).rank ≤ H ∧ Law g H (uniform I) (uniform I) (factor H) w

theorem of_failure (t : ℕ) (hc : ¬ Claim) : Obstructions t := by
  intro A p
  obtain ⟨I,_,_,g,_,H,k,ha,h⟩ := (failure_iff_family t).mp hc A p
  refine ⟨I,inferInstance,inferInstance,g,H,k,ha,h.large,h.saving,h.symmetric,h.guard,
    h.universal,h.joint,h.lists,fun u v hu hv => ?_⟩
  obtain ⟨w,hw⟩ := all_priors h.guard h.symmetric u v hu hv
  exact ⟨w,hw,law_heavy h.guard h.symmetric hu hv hw⟩

theorem Obstructions.uniform_laws {t : ℕ} (h : Obstructions t) : UniformLaws := by
  intro A p
  obtain ⟨I,_,_,g,H,_,ha,_,_,_,hg,_,_,_,hv⟩ := h A p
  obtain ⟨w,hw,_⟩ := hv _ _ (uniform_prior hg.pos) (uniform_prior hg.pos)
  exact ⟨I,inferInstance,inferInstance,g,w,H,ha,hw⟩

theorem UniformLaws.failure (h : UniformLaws) : ¬ Claim := by
  intro hc
  obtain ⟨A,p,he⟩ := claim_iff_menus.mp hc
  obtain ⟨I,_,_,g,w,H,hq,hw⟩ := h A p
  have hh := (quota_size A p _).2.trans hq
  have hS : Smooth w (factor H) := by
    intro x y
    have hp : 0 < (Fintype.card I:ℝ) := by positivity
    rw [hw.one,mul_one]
    apply (mul_le_mul_of_nonneg_left (hw.density x y) (by unfold area; positivity)).trans_eq
    unfold area uniform
    field_simp
  obtain ⟨b,S,T,hb⟩ := edge_of_menus (he I I g) (show 0 < H by omega)
    hh (factor H) w hw.pos hS
  rw [← vote_box] at hb
  exact ((quiet_iff_balanced hw.one).mpr hw.balanced b S T).not_ge hb

theorem failure_iff_couplings (t : ℕ) : ¬ Claim ↔ Obstructions t :=
  ⟨of_failure t,fun h => h.uniform_laws.failure⟩

theorem failure_iff_uniform : ¬ Claim ↔ UniformLaws :=
  ⟨fun hc => (of_failure 0 hc).uniform_laws,UniformLaws.failure⟩

end LogRank.Coupling
