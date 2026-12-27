module

public import LogRank.LabelGraph

/-! A single ordered rectangle of disjoint vertex positions. Its
event only reads the dictionaries on the first side of the pair. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p : ℕ}

set_option synthInstance.maxSize 2048

abbrev Positions (t : ℕ) := Fin t ⊕ Fin t
abbrev Choice (t N : ℕ) := Positions t ↪ Fin N

def separate : Sample t n q ≃ Rows t n q × Dictionary t n q where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun p := fun i => (p.1 i,p.2 i)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def parts : (Positions t → Vertex n q) ≃ Sample t n q × Sample t n q where
  toFun z := (fun i => z (.inl i), fun i => z (.inr i))
  invFun p := Sum.elim p.1 p.2
  left_inv z := by funext i; cases i <;> rfl
  right_inv := fun _ => rfl

def event (z : Positions t → Vertex n q) : ℝ :=
  panel (fun i => (z (.inl i)).1) (fun i => (z (.inl i)).2)
    (fun j => (z (.inr j)).1)

theorem event_nn (z : Positions t → Vertex n q) : 0 ≤ event z := panel_nn _ _ _

theorem event_full (z : Sample N n q) (l : Choice t N)
    (h : ∀ i j, bothWays z (l i) (l j) = true) : event (z ∘ l) = 1 := by
  have he (i j : Fin t) :
      answer (z (l (.inl i))).1 (z (l (.inl i))).2 (z (l (.inr j))).1 = true :=
    (Bool.and_eq_true _ _ |>.mp (h (.inl i) (.inr j))).1
  simp [event,panel,success,he]

theorem event_price (he : t = 3^n*u) (ht : 0 < t) (hq : alphabet n t u ≤ q) :
    avg (@event n t q) ≤ fee t ^ t := by
  have hp := (alphabet_pos n u ht).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,hp⟩⟩
  let E : (Positions t → Vertex n q) ≃
      (Rows t n q × Dictionary t n q) × (Rows t n q × Dictionary t n q) :=
    parts.trans (Equiv.prodCongr separate separate)
  let F (p : (Rows t n q × Dictionary t n q) × (Rows t n q × Dictionary t n q)) :=
    panel p.1.1 p.1.2 p.2.1
  rw [avg_equiv E event F (fun _ => rfl),avg_prod]
  simp only [F,avg_prod,avg_const]
  apply le_trans _ (avg_const (Rows t n q) (fee t ^ t)).le
  apply avg_le
  intro a
  rw [avg_comm (fun d c => panel a d c)]
  exact panel_price a le_rfl he ht hq

theorem event_many (he : t = 3^n*u) (ht : 0 < t) (hq : alphabet n t u ≤ q)
    (l : Choice t N) (p : ℕ) :
    avg (fun z : Fin p → Sample N n q => ∏ i, event (z i ∘ l)) ≤ (fee t ^ t)^p := by
  have hx := (alphabet_pos n u ht).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,hx⟩⟩
  rw [avg_power (fun z : Sample N n q => event (z ∘ l)),avg_reindex l event]
  have hp : 0 ≤ avg (@event n t q) :=
    div_nonneg (sum_nonneg fun z _ => event_nn z) (by positivity)
  exact pow_le_pow_left₀ hp (event_price he ht hq) p

end LogRank.FourTree
