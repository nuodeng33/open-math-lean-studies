module

public import AHistory.Absorption

/-! Every genuine fifth gate with degrees twelve and four satisfies the first short-remainder test. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma first_ordered (run : Grow 4 W) (via4 : Via W 12 4 V)
    (hM : M ∈ V) (hD : D ∈ V) (hm : M.Monic) (hd : D.Monic)
    (em : M.natDegree = 16) (ed : D.natDegree = 12) : First M D := by
  have existsT : ∃ F ∈ W, F.natDegree = 12 := by
    obtain ⟨f,hf,_,_,_,_,df,_⟩ := via4
    exact ⟨_,hf,df⟩
  obtain ⟨T,hT,dT⟩ := existsT
  cases run with
  | @step _ U x y h3 hx hy =>
    have c : Cap U 8 := h3.cap
    have dxy := (full_deg c hT (by omega)).trans dT
    have cw : Cap (addRow U (x*y)) 12 := c.add dxy.le
    have hD₀ := via4.cut cw (by decide) hD (by omega)
    have hDV : D ∉ U := fun h => by have := c _ h;omega
    obtain ⟨F,hF,Q,hQ,mF,mQ,dF,dQ,low⟩ :=
      via4.represent cw (by decide) hM hm em
    apply first_of_absorption c (exchange hD₀ hDV).symm hd hF mF dF dQ low
    intro z hz
    rcases third_cases h3 with small|⟨b,H,t⟩
    · exact ⟨0,by rw [zero_smul,sub_zero]
                  exact natDegree_mul_le.trans (Nat.add_le_add (small _ hz) dQ.le)⟩
    have qold := cut c (by omega) hQ (by omega)
    exact t.absorb (t.twelve hx hy dxy) hD₀ hd ed qold mQ dQ hz

theorem first_gate (run : Grow 4 W) (hf : f ∈ W) (hg : g ∈ W)
    (df : f.natDegree = 12) (dg : g.natDegree = 4)
    (hM : M ∈ addRow W (f*g)) (hD : D ∈ addRow W (f*g))
    (hm : M.Monic) (hd : D.Monic) (em : M.natDegree = 16) (ed : D.natDegree = 12) :
    First M D := first_ordered run (via hf hg df dg (by decide) (by decide)) hM hD hm hd em ed

end
end MultiplicationBudget.ABCCommon
