module

public import LogRank.JetAdvSpread

/-! Restriction to old letters commutes with the unshuffle product. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

theorem split_map {L : Type} (g : Z → L) (u : List Z) (f : List L → List L → ℝ) :
    splitSum (u.map g) f = splitSum u (fun a b => f (a.map g) (b.map g)) := by
  induction u generalizing f with
  | nil => rfl
  | cons z u ih =>
    simp only [List.map_cons,splitSum,ih]

def peek (v : Key Z d → ℝ) (l : List Z) : ℝ :=
  if h : l.length ≤ d then v ⟨l,h⟩ else 0

theorem peek_val (v : Key Z d → ℝ) (w : Key Z d) :
    peek v w.val = v w := by
  rw [peek,dite_eq_left w.property]

variable [Fintype Z]

theorem mix_read (u v : Key Z d → ℝ) (w : Key Z d) :
    mix u v w = splitSum w.val (fun a b => peek u a * peek v b) := by
  rw [← cut_read]
  simp only [peek_val]
  rfl

theorem J_peek (u : Key (W Z d) d → ℝ) (a : List Z) :
    peek u (a.map Sum.inl) = peek ((J Z d)ᵀ *ᵥ u) a := by
  by_cases ha : a.length ≤ d
  · exact (peek_val u (old ⟨a,ha⟩)).trans
      ((J_read u ⟨a,ha⟩).symm.trans (peek_val _ ⟨a,ha⟩).symm)
  simp [peek,ha]

theorem J_mix (u v : Key (W Z d) d → ℝ) :
    (J Z d)ᵀ *ᵥ mix u v = mix ((J Z d)ᵀ *ᵥ u) ((J Z d)ᵀ *ᵥ v) := by
  funext w
  rw [J_read,mix_read,mix_read]
  simp only [old,split_map,J_peek]

theorem J_one (Z : Type) [Fintype Z] (d : ℕ) :
    (J Z d)ᵀ *ᵥ one (W Z d) d = one Z d := by
  rw [← eval_zero,J_eval]
  exact eval_zero Z d

end LogRank.Jet
