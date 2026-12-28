module

public import PairPrefix.ClosedHead

/-! PAIR-CHARTS. Each ordinary joint approximation yields centered monic sequences of true pairs. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

def Approaches (m n : ℕ) (R : ℝ[X] → ℝ[X] → Prop) (G D : ℝ[X]) :=
  ∃ g d : ℕ → ℝ[X], (∀ i, Head m (g i) ∧ Head n (d i) ∧ R (g i) (d i)) ∧
    Tendsto (fun i => (vec m (g i),vec n (d i))) atTop (𝓝 (vec m G,vec n D))

theorem normalized_sequences {R : ℝ[X] → ℝ[X] → Prop}
    (h : Supports m n R) (hm : 0 < m) (hn : 0 < n) (hg : Head m G) (hd : Head n D) :
    (vec m G,vec n D) ∈ closure (joint m n R) ↔ Approaches m n R G D := by
  rw [normalization_iff h hm hn hg hd]
  constructor
  · intro he
    obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp he
    unfold normalized at hz
    simp only [mem_ofPred_eq] at hz
    choose g d hg' hd' hp eq using hz
    rw [funext eq] at ht
    exact ⟨g,d,fun i => ⟨hg' i,hd' i,hp i⟩,ht⟩
  rintro ⟨g,d,hgd,ht⟩
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun i =>
    ⟨g i,d i,(hgd i).1,(hgd i).2.1,(hgd i).2.2,rfl⟩)

theorem closureB (hg : Head 20 G) (hd : Head 12 D) :
    (vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔ Approaches 20 12 Pair G D :=
  normalized_sequences supportsB (by decide) (by decide) hg hd

theorem closureC (hp : Head 24 P) (hd : Head 8 D) :
    (vec 24 P,vec 8 D) ∈ closure (joint 24 8 Pair12) ↔ Approaches 24 8 Pair12 P D :=
  normalized_sequences supportsC (by decide) (by decide) hp hd

end
end MultiplicationBudget.PairPrefix
