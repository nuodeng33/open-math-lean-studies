import HalfRadical

namespace HalfSquare

variable {V : Type*} [AddCommGroup V] {L : Form V}
  {U : Submodule ℤ ℤ} {d : ℤ} {e f x y : V}

def Point (L : Form V) (D W : Ext V) : Prop :=
  marked L D ∧ pairing L D W = 0 ∧ square L W = 0

structure Coverage (L : Form V) (U : Submodule ℤ ℤ) (k : ℤ) : Prop where
  value : k ∈ U
  endpoint : ∀ D W, Point L D W → ∀ Z, 4*k ∣ pairing L W Z
  attained : ∃ D W Z, Point L D W ∧ pairing L D Z = 0 ∧ pairing L W Z = 4*k

lemma Pattern.charged {L : Form V} (p : Pattern L 2)
    {W : Ext V} (hW : square L W = 0) :
    ∀ Z, 4 ∣ pairing L W Z := by
  have hx : L.q W.2 = W.1^2 := sub_eq_zero.mp hW
  have h2 := p.qdiv W.2
  rw [hx] at h2
  have he : 2 ∣ W.1 := by
    have hn : W.1^2 % 2 = 0 := by omega
    rcases Int.emod_two_eq_zero_or_one W.1 with ha | ha
    · omega
    · simp [sq,Int.mul_emod,ha] at hn
  obtain ⟨a,ha⟩ := he
  have h4 : 2*2 ∣ L.q W.2 :=
    ⟨a^2,by rw [hx,ha];ring⟩
  intro Z
  exact Int.dvd_sub (p.radical h4 Z.2) ⟨a*Z.1,by rw [ha];ring⟩

end HalfSquare
