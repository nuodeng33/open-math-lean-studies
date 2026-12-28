module

public import MeanPair.Euclidean
public import AHistory.Equal

/-! MEAN-PAIR. Necessity for genuine last products with either ordered pair of degrees. The earlier gates are unrestricted. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

def lastGate (m n : ℕ) (M D : ℝ[X]) :=
  ∃ V, Grow 4 V ∧ ∃ f ∈ V, ∃ g ∈ V, f.natDegree = m ∧ g.natDegree = n ∧
    M ∈ addRow V (f*g) ∧ D ∈ addRow V (f*g)

def leaf (m n : ℕ) := closure (joint 16 12 (lastGate m n))

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma locus_leaf (m n : ℕ) : locus m n ⊆ leaf m n := by
  apply closure_mono
  rintro _ ⟨M,D,h,hm,hd,rfl⟩
  obtain ⟨_,_,hg,f,hf,g,hm',df,dg,hM⟩ := h.fifth
  exact ⟨M,D,⟨_,hg,f,hf,g,hm',df,dg,hM,oldRow (newRow _ _)⟩,hm,hd,rfl⟩

lemma normalized_gate {x : Grid} (h : x ∈ joint 16 12 (lastGate m n)) (hx : Regular x) :
    lastGate m n (monicM x) (monicD x) ∧ Top 16 (monicM x) ∧ Top 12 (monicD x) := by
  obtain ⟨M,D,hp,a,b,h₁,h₂,hm,hd⟩ := from_joint h hx
  obtain ⟨V,hv,f,hf,g,hg,df,dg,hM,hD⟩ := hp
  rw [h₁,h₂]
  exact ⟨⟨V,hv,f,hf,g,hg,df,dg,cMul _ hM,cMul _ hD⟩,hm,hd⟩

lemma first_required {x : Grid} (h : x ∈ joint 16 12 (lastGate 12 4)) (hx : Regular x) :
    rRow x = 0 := by
  obtain ⟨⟨_,run,f,hf,g,hg,df,dg,hM,hD⟩,hm,hd⟩ := normalized_gate h hx
  exact (resR_iff hm hd).mpr (first_gate run hf hg df dg hM hD hm.monic hd.monic
    hm.degree hd.degree)

lemma second_required {x : Grid} (h : x ∈ joint 16 12 (lastGate 8 8)) (hx : Regular x) :
    bRow x = 0 ∧ cRow x = 0 := by
  obtain ⟨⟨_,run,f,hf,g,hg,df,dg,hM,hD⟩,hm,hd⟩ := normalized_gate h hx
  exact (resBC_iff hm hd).mpr (second_gate run hf hg df dg hM hD hm.monic hd.monic
    hm.degree hd.degree)

end
end MultiplicationBudget.MeanPair
