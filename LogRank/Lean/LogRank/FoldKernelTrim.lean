module

public import LogRank.FoldKernelWeighted
public import LogRank.GradeBroad
public import LogRank.SquareDeepPad
public import LogRank.SquareSlotScale

/-! Word restriction, grade cutoff and letter attenuation under a change of alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Grade Square
open scoped Classical

variable {Z V : Type} {d D : ℕ} {w : Z → ℕ} {u : V → ℕ} {r : Z → ℝ} {s : V → ℝ}

theorem along_eval (e : Z ↪ V) (he : ∀ a, s (e a) = r a) (a : Key Z d) :
    Jet.eval s (along d e a) = Jet.eval r a := by
  change ((a.val.map e).map s).prod = _
  rw [List.map_map,show s ∘ e = r from funext he]
  rfl

theorem along_embed (h : d ≤ D) (e : Z ↪ V) (a : Key Z d) :
    along D e (embed Z h a) = embed V h (along d e a) := rfl

variable [Fintype Z]

theorem truncate_inject (h : d ≤ D) (e : Z ↪ V) (v : Key Z D → ℝ) :
    truncate h (inject D e *ᵥ v) = inject d e *ᵥ truncate h v := by
  funext a
  by_cases ha : a ∈ Set.range (along d e)
  · obtain ⟨b,rfl⟩ := ha
    rw [inject_mulVec,truncate,← along_embed,inject_mulVec]
    rfl
  rw [inject_zero _ _ _ ha,truncate]
  apply inject_zero
  rintro ⟨b,hb⟩
  have hl : b.val.length ≤ d := by
    rw [← along_length e b,hb]
    exact a.property
  exact ha ⟨⟨b.val,hl⟩,Subtype.ext (congrArg (fun z : Key V D => z.val) hb)⟩

theorem attenuate_inject (e : Z ↪ V) (he : ∀ a, s (e a) = r a) (v : Key Z d → ℝ) :
    attenuate s (inject d e *ᵥ v) = inject d e *ᵥ attenuate r v := by
  funext a
  by_cases ha : a ∈ Set.range (along d e)
  · obtain ⟨b,rfl⟩ := ha
    rw [attenuate,inject_mulVec,along_eval e he,inject_mulVec]
    rfl
  rw [attenuate,inject_zero _ _ _ ha,inject_zero _ _ _ ha,zero_div]

theorem low_inject (G : ℕ) (e : Z ↪ V) (he : ∀ a, u (e a) = w a) (v : Key Z d → ℝ) :
    low u G (inject d e *ᵥ v) = inject d e *ᵥ low w G v := by
  funext a
  by_cases ha : a ∈ Set.range (along d e)
  · obtain ⟨b,rfl⟩ := ha
    rw [low,inject_mulVec,along_wt e he,inject_mulVec]
    rfl
  rw [low,inject_zero _ _ _ ha,inject_zero _ _ _ ha,ite_self]

theorem inject_pad [Fintype V] (h : d ≤ D) (e : Z ↪ V) :
    inject D e * keyPad Z h = keyPad V h * inject d e := by
  ext a b
  rw [keyPad_right]
  simp [Matrix.mul_apply,inject,keyPad,along_embed]
  split_ifs with h
  · exact ite_eq_left h
  exact ite_eq_right h

end LogRank.Fold
