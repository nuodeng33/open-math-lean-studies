module

public import LogRank.TurnsSwitch

/-! Realize alternating messages by binary queries with the same bound on
speaker changes, including the announcement of the final answer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open LogRankConjecture
variable {X Y : Type} {k r d a : ℕ}

/-- All bits in this prefix are sent by the row player. For a zero
budget the chosen continuation is already the required tree. -/
private theorem prefix_bits (msg : X → Fin a → Bool)
    (go : (Fin a → Bool) → Protocol X Y)
    (hd : ∀ i, (go i).depth ≤ d) (hc : ∀ i, changes false (go i) ≤ k) :
    ∃ P : Protocol X Y, P.depth ≤ a + d ∧ changes false P ≤ k ∧
      ∀ x y, P.eval x y = (go (msg x)).eval x y := by
  induction a with
  | zero =>
    let v : Fin 0 → Bool := Fin.elim0
    refine ⟨go v,by simpa using hd v,hc v,fun x y => ?_⟩
    rw [Subsingleton.elim (msg x) v]
  | succ a ih =>
    have step (b : Bool) := ih (fun x => Fin.tail (msg x))
      (fun s => go (Fin.cons b s)) (fun _ => hd _) (fun _ => hc _)
    choose next hn hh he using step
    refine ⟨Protocol.sendLeft (fun x => msg x 0) next,?_,?_,fun x y => ?_⟩
    · rw [Protocol.depth]
      have := max_le (hn false) (hn true)
      omega
    · simpa [changes] using max_le (hh false) (hh true)
    · rw [Protocol.eval,he]
      exact congrArg (fun u => (go u).eval x y) (Fin.cons_self_tail (msg x))

private theorem change_start (P : Protocol X Y) :
    changes true P ≤ changes false P + 1 := by
  cases P <;> simp [changes] <;> omega

theorem Play.tree {l : List ℕ} {f : X → Y → Bool} (hp : Play l f) :
    ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ l.sum + 1 ∧ changes false P ≤ l.length := by
  induction hp with
  | done out he =>
    exact ⟨Protocol.sendLeft out Protocol.leaf,funext fun x => funext fun y => he x y,
      le_rfl,le_rfl⟩
  | @send X Y f w l first g _ he ih =>
    choose P hP hd hc using ih
    choose Q hQ hdepth hchange using fun i => flip (P i)
    let e : Fin (2^w) ≃ (Fin w → Bool) :=
      Fintype.equivOfCardEq (by simp)
    have h₁ (u : Fin w → Bool) : (Q (e.symm u)).depth ≤ l.sum + 1 :=
      (hdepth _).trans_le (hd _)
    have h₂ (u : Fin w → Bool) : changes false (Q (e.symm u)) ≤ l.length + 1 := by
      rw [hchange]
      exact (change_start _).trans (Nat.add_le_add_right (hc _) _)
    obtain ⟨t,ht,hs,h⟩ := prefix_bits (fun x => e (first x)) (fun u => Q (e.symm u)) h₁ h₂
    refine ⟨t,funext fun x => funext fun y => ?_,ht.trans (by simp [add_assoc]),hs⟩
    rw [h,e.symm_apply_apply,hQ,hP]
    exact he x y

theorem Universal.tree {l : List ℕ} (hu : Universal l r)
    [Fintype X] [Fintype Y] {f : X → Y → Bool} (hr : (commMatrix f).rank ≤ r) :
    ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ l.sum + 1 ∧ switches P ≤ l.length := by
  obtain ⟨P,he,hd,hc⟩ := (hu X Y f hr).tree
  exact ⟨P,he,hd,(switches_le P).trans hc⟩

/-- The exponent bound holds for the original protocol trees with at
most k changes along each path. The same constant works at every rank. -/
theorem tree_upper (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → ∃ P : Protocol X Y, P.eval = f ∧
        (P.depth : ℝ) ≤ C*((r:ℝ)+1)^((k:ℝ)⁻¹+ε) ∧ switches P ≤ k := by
  obtain ⟨C,hC,h⟩ := all_upper k hk hε
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hr
  obtain ⟨l,hl,hb,hu⟩ := h r
  obtain ⟨P,he,hd,hc⟩ := hu.tree hr
  exact ⟨P,he,(show (P.depth : ℝ) ≤ (l.sum : ℝ) + 1 by exact_mod_cast hd).trans hb,hc.trans_eq hl⟩

end LogRank.Turns
