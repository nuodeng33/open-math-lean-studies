module

public import RankCompetition.TR05.JetMaxEdge

/-!
A finite check on the three short sides. The choice of the paired
factor is part of the certificate, with no rank search in tensor space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {a b c r t D : ℕ}

def Ready (a b c r t : ℕ) : Prop :=
  t ≤ a ∧ t ≤ b ∧ r ≤ c/2*t ∧
    r ≤ t + (a-t)*(b-t) + t/2*((a-t)+(b-t))

instance (a b c r t : ℕ) : Decidable (Ready a b c r t) := by
  unfold Ready
  infer_instance

def Choice (a b c r : ℕ) : Prop :=
  (∃ t, Ready a b c r t) ∨ (∃ t, Ready b c a r t) ∨ (∃ t, Ready a c b r t)

theorem Ready.smaller {k : ℕ} (h : Ready a b c r t) (hk : k ≤ r) : Ready a b c k t :=
  ⟨h.1,h.2.1,hk.trans h.2.2.1,hk.trans h.2.2.2⟩

def shortCheck (a b c : ℕ) : Prop :=
  let r := (a*b*c-1)/(a+b+2*c-3)+1
  Ready a b c r ((r-1)/(c/2)+1) ∨ Ready b c a r ((r-1)/(a/2)+1)

instance (a b c : ℕ) : Decidable (shortCheck a b c) := by
  unfold shortCheck
  infer_instance

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
theorem short_table : ∀ i j k : Fin 12, i.val ≤ j.val → j.val ≤ k.val →
    shortCheck (i.val+4) (j.val+4) (k.val+4) := by
  decide +kernel

theorem short (ha : 4 ≤ a) (hb : a ≤ b) (hbc : b ≤ c) (hc : c < 16)
    (hd : D+3 = a+b+2*c) (hw : (r-1)*D < a*b*c) : Choice a b c r := by
  have hr : r ≤ (a*b*c-1)/(a+b+2*c-3)+1 := by
    have hp : 0 < D := by omega
    have he := (Nat.le_div_iff_mul_le hp).mpr (show (r-1)*D ≤ a*b*c-1 by omega)
    rw [show a+b+2*c-3=D by omega]
    omega
  have ht := short_table ⟨a-4,by omega⟩ ⟨b-4,by omega⟩ ⟨c-4,by omega⟩
    (show a-4 ≤ b-4 by omega) (show b-4 ≤ c-4 by omega)
  simp only [Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hb),
    Nat.sub_add_cancel (ha.trans (hb.trans hbc))] at ht
  rcases ht with h|h
  · exact Or.inl ⟨_,h.smaller hr⟩
  exact Or.inr (Or.inl ⟨_,h.smaller hr⟩)

end RankCompetition.TR05.Jet.MaxAxis
