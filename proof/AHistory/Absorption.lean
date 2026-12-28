module

public import AHistory.Second

/-! The quartic multiplier absorbs the old twelve and the extra octic correction. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma Tower.twelve_difference (t : Tower V b H) (run : Via V 8 4 W)
    (hD : D ∈ W) (hd : D.Monic) (ed : D.natDegree = 12)
    (hQ : Q ∈ V) (mq : Q.Monic) (eq : Q.natDegree = 4) :
    (H*Q-D).natDegree ≤ 10 := by
  obtain ⟨F,hF,L,hL,mF,mL,dF,dL,low⟩ := run.represent t.cap (by decide) hD hd ed
  have ha := E₂_diff (t.low hQ (by omega)) (t.low hL (by omega)) mq mL eq dL
  have hb := E₂_cap b _ ((E₂ b).neg_mem (t.octic_rest hF mF dF))
  rw [neg_sub] at hb
  have hc := t.cap _ low
  have h := t.degree
  rw [show H*Q-D = H*(Q-L)+(H-F)*L-(D-F*L) by ring]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
    (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))) (by omega))

lemma Tower.absorb (t : Tower V b H) (run : Via V 8 4 W)
    (hD : D ∈ W) (hd : D.Monic) (ed : D.natDegree = 12)
    (hQ : Q ∈ V) (mq : Q.Monic) (eq : Q.natDegree = 4) (hp : p ∈ V) :
    ∃ c : ℝ, (p*Q-c • D).natDegree ≤ 10 := by
  have hc := t.twelve_difference run hD hd ed hQ mq eq
  rw [t.eq] at hp
  obtain ⟨v,hv,c,rfl⟩ := splitRow hp
  have := E₂_cap b _ hv
  refine ⟨c,?_⟩
  rw [add_mul,smul_mul_assoc,add_sub_assoc,← smul_sub]
  exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (by omega))
    ((natDegree_smul_le ..).trans hc))

lemma first_of_absorption (cap : Cap V 8)
    (e : W = addRow V D) (hd : D.Monic)
    (hF : F ∈ W) (mf : F.Monic) (ef : F.natDegree = 12)
    (eq : Q.natDegree = 4) (hM : M-F*Q ∈ W)
    (fix : ∀ z ∈ V, ∃ a : ℝ, (z*Q-a • D).natDegree ≤ 10) : First M D := by
  subst W
  have hz := high_rep cap hF (by omega) mf hd
  obtain ⟨a,ha⟩ := fix _ hz
  obtain ⟨v,hv,c,ec⟩ := splitRow hM
  refine ⟨Q+C (c+a),(natDegree_add_le ..).trans (max_le eq.le (by simp)),?_⟩
  have h : M-D*(Q+C (c+a)) = v+((F-D)*Q-a • D) := by
    rw [sub_eq_iff_eq_add.mp ec]
    simp only [smul_eq_C_mul,map_add]
    ring
  rw [h]
  exact (natDegree_add_le ..).trans (max_le ((cap _ hv).trans (by decide)) ha)

end
end MultiplicationBudget.ABCCommon
