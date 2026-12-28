module

public import TaperedConstruction.Request

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

namespace Widths
variable {ι : Type*} {p : Widths} {s r : ℕ} {V W : Bank ι}
  {d old f g : Request ι} {Y F : ℕ → Formal ι}

def OnLayer (p : Widths) (s : ℕ) (V : Bank ι) (Y : ℕ → Formal ι) (d f : Request ι) : Prop :=
  ∀ i < p.w (s+1),
    Usable V (p.cap (s+1)) (Y i) ∧ origin (Y i) = (p.dataAt (s+1)).Y i ∧
      ∀ j, variation j (Y i) + f i j = d i j

theorem OnLayer.source_available (h : p.OnLayer s W Y d f)
    (prev : p.Prepared s V) (incl : V ≤ W) : p.Prepared (s+1) W := by
  intro t ht
  rcases lt_or_eq_of_le ht with lt|rfl
  · exact (prev t (by omega)).trans (available_mono incl le_rfl)
  rw [dataAt]
  refine sup_le ((prev s le_rfl).trans
    (available_mono incl (p.cap_mono (Nat.le_succ _)))) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  have hx := h i i.isLt
  refine ⟨Y i,hx.1,?_⟩
  rw [hx.2.1,dataAt]

theorem Prepared.reserve (prev : p.Prepared (s+1) W) (h : p.Ready (s+1) W) :
    p.reserved s ≤ available W (p.cap (s+1)) := by
  refine sup_le (prev _ le_rfl) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
  exact (available_mono (le_refl W) (p.cap_mono (Nat.le_succ s))) h.diag_available

variable [Fintype ι]

theorem Split.execute (h : p.Split s d old f g) (ready : p.Ready (s+1) V)
    (hc : p.cap (s+1) ≤ r) (prepared : p.Prepared s V) (carry : p.Carries s V F old) :
    ∃ W, Build r V (p.w (s+1)) W ∧ ∃ Y, p.OnLayer s W Y d f := by
  have prev (i : ℕ) (hi : i < p.w (s+1)) :
      Usable V (p.cap s) (F i) ∧ origin (F i) = (p.dataAt s).Y i ∧
        ∀ j, variation j (F i) = old i j := by
    have h' := carry i (hi.trans_le (p.w_le _))
    rwa [p.stop_active (hi.trans_le (p.taper (Nat.le_succ s)))] at h'
  have second (i : ℕ) : ∃ Q, i < p.w (s+1) →
      Usable V (p.cap s) Q ∧ origin Q = X^i ∧ ∀ j, variation j Q = g i j := by
    by_cases hi : i < p.w (s+1)
    · obtain ⟨G,hG,h₀,h₁⟩ := inject (g i)
        (fun j => prepared s le_rfl (h.active i hi j).2.1)
      exact ⟨fixed (X^i) + G,fun _ =>
        ⟨(ready.initial_bound (hi.trans_le (p.w_le _))).add hG,by simp [h₀],fun j => by simp [h₁]⟩⟩
    · exact ⟨0,fun hlo => (hi hlo).elim⟩
  choose Q hQ using second
  obtain ⟨W,hw,hu⟩ := ready.layer hc (fun i hi => (prev i hi).1) (fun i hi => (hQ i hi).1)
  refine ⟨W,hw,fun i => p.wire s i (F i) (Q i),fun i hi => ⟨hu i hi,?_,fun j => ?_⟩⟩
  · dsimp only [wire]
    rw [corrected_origin,(prev i hi).2.1,(hQ i hi).2.1,dataAt]
    rfl
  · dsimp only [wire]
    rw [corrected_variation,(prev i hi).2.2,(hQ i hi).2.2]
    exact (h.active i hi j).2.2.symm

theorem Split.finish (h : p.Split s d old f g) (carry : p.Carries s V F old) (incl : V ≤ W)
    (onLayer : p.OnLayer s W Y d f) (reserved : p.reserved s ≤ available W (p.cap (s+1))) :
    ∃ P, p.Carries (s+1) W P d := by
  have each (i : ℕ) : ∃ P, i < p.w 0 → let t := p.stop (s+1) i
      Usable W (p.cap t) P ∧ origin P = (p.dataAt t).Y i ∧
        ∀ j, variation j P = d i j := by
    by_cases hi : i < p.w (s+1)
    · obtain ⟨G,hG,h₀,h₁⟩ := inject (f i) (fun j => reserved (h.active i hi j).1)
      obtain ⟨hu,he,hv⟩ := onLayer i hi
      refine ⟨Y i + G,fun _ => ?_⟩
      rw [p.stop_active hi]
      exact ⟨hu.add hG,by simp [h₀,he],fun j => by rw [variation_add,h₁,hv]⟩
    · refine ⟨F i,fun h₀ => ?_⟩
      obtain ⟨hu,he,hv⟩ := carry i h₀
      rw [stop,ite_eq_right hi]
      exact ⟨hu.transport incl,he,fun j => (hv j).trans (congrFun (h.frozen i (not_lt.mp hi)) _)⟩
  choose P hp using each
  exact ⟨P,hp⟩

end Widths
end
end MultiplicationBudget.TaperedConstruction
