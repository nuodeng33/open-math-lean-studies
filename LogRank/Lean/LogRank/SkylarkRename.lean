module

public import LogRank.SkylarkRead

/-! Permutation invariance and the empty suffix under extension by zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


omit [Fintype Z] [Fintype V] in
theorem perm_preimage (e : Z ↪ V) {a : Key V d} {w : Key Z d}
    (h : a.val.Perm (along d e w).val) :
    ∃ v : Key Z d, a = along d e v ∧ v.val.Perm w.val := by
  change a.val.Perm (w.val.map e) at h
  have hh : (∃ l : List Z, a.val = List.map e l ∧ l.Perm w.val) := by
    have h₁ := congrFun (congrFun (List.eq_map_comp_perm e) a.val) w.val
    exact (propext_iff.mp h₁).mpr h
  obtain ⟨l,hl,hp⟩ := hh
  exact ⟨⟨l,hp.length_eq.trans_le w.property⟩,Subtype.ext hl,hp⟩

omit [Fintype V] in
theorem rename (e : Z ↪ V) (hv : central v) : central (inject d e *ᵥ v) := by
  intro a b h
  by_cases hb : b ∈ Set.range (along d e)
  · obtain ⟨w,rfl⟩ := hb
    obtain ⟨u,hu,hp⟩ := perm_preimage e h
    rw [hu,inject_mulVec,inject_mulVec,hv u w hp]
  have ha : a ∉ Set.range (along d e) := by
    rintro ⟨w,rfl⟩
    obtain ⟨u,hu,_⟩ := perm_preimage e h.symm
    exact hb ⟨u,hu.symm⟩
  rw [inject_zero e _ _ ha,inject_zero e _ _ hb]

theorem empty_column (hv : v (empty Z d) = 0) :
    kernel v *ᵥ Jet.one Z d = up Z d *ᵥ v := by
  have h := congrArg (fun A : Op Z d => A *ᵥ Jet.one Z d) (Jade.unit_factor hv)
  simp only [← mulVec_mulVec,Jade.spike] at h
  have he (x : Coef Z d) : vecMulVec x (Jet.one Z d) *ᵥ Jet.one Z d = x := by
    funext i
    simp [mulVec,dotProduct,vecMulVec_apply,Jet.one,mul_ite]
  rwa [he,he] at h

end LogRank.Skylark
