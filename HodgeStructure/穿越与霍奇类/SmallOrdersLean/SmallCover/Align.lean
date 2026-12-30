import SmallCover.Orders

namespace SmallCover

def Input (r : Row) : Prop :=
  ∃ n a b c : Nat, r = table n a b c ∧ Selected n ∧ a < n ∧ b < n ∧ c < n ∧
    valid r = true ∧ active (profile (axis n) r) = true

def Arrives (r : Row) (s : List Nat) : Prop :=
  ∃ p : Step, permitted r p = true ∧
    1 < (moved r p).1 ∧ (axis r.1) % (moved r p).1 = 0 ∧
    (profile (axis r.1) (moved r p) = s ∨ opposite (profile (axis r.1) (moved r p)) = s)

def label (r : Row) : Nat := key (profile (axis r.1) r)

theorem realizes {r : Row} (h : Input r) :
    Arrives r (target (axis r.1) (label r)) := by
  rcases h with ⟨n,a,b,c,rfl,hN,ha,hb,hc,hv,hs⟩
  have ok := live hN ha hb hc hv hs
  refine ⟨strategy (table n a b c), ?_⟩
  simp only [certified, Bool.and_eq_true, matchTarget, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem align {r s : Row} (hr : Input r) (hs : Input s)
    (hL : axis r.1 = axis s.1) (hK : label r = label s) :
    ∃ t, Arrives r t ∧ Arrives s t := by
  exact ⟨_, realizes hr, by rw [hL,hK]; exact realizes hs⟩

theorem align_finite {I : Type} (f : I → Row) (h : ∀ i, Input (f i))
    (L k : Nat) (hL : ∀ i, axis (f i).1 = L) (hK : ∀ i, label (f i) = k) :
    ∃ t, ∀ i, Arrives (f i) t := by
  refine ⟨target L k, fun i => ?_⟩
  have z := realizes (h i)
  rwa [hL i, hK i] at z

end SmallCover
