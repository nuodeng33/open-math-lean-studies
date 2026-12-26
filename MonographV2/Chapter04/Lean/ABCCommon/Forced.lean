module

public import ABCCommon.Via

/-! Fourth-gate degree alternatives, and forced three-product towers for actual A, B and C readout pairs. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma Tower.twelve (t : Tower V b H) (hf : f ∈ V) (hg : g ∈ V)
    (hd : (f*g).natDegree = 12) : Via V 8 4 (addRow V (f*g)) := by
  have := t.degrees hf
  have := t.degrees hg
  have := deg_product (f := f) (g := g) (by omega)
  exact via_order hf hg (by omega) (by decide) (by decide)

lemma Tower.sixteen (t : Tower V b H) (hf : f ∈ V) (hg : g ∈ V)
    (hd : (f*g).natDegree = 16) : Via V 8 8 (addRow V (f*g)) := by
  have := t.cap _ hf
  have := t.cap _ hg
  have := deg_product (f := f) (g := g) (by omega)
  exact via hf hg (by omega) (by omega) (by decide) (by decide)

lemma old_or_deg (hv : Cap V k) (hp : k < p.natDegree) (hg : g ∈ addRow V p) :
    g ∈ V ∨ g.natDegree = p.natDegree := by
  by_cases he : g.natDegree < p.natDegree
  · exact .inl (cut hv hp hg he)
  exact .inr (full_deg hv hg (by omega)).symm

lemma via_twenty (hv : Cap V 8) (hp : p.natDegree = 12)
    (hf : f ∈ addRow V p) (hg : g ∈ addRow V p)
    (hd : (f*g).natDegree = 20) :
    (∃ H ∈ V, H.natDegree = 8) ∧ Via (addRow V p) 12 8 (addRow (addRow V p) (f*g)) := by
  have := deg_product (f := f) (g := g) (by omega)
  rcases old_or_deg hv (by omega) hf with f₀|f₀ <;>
    rcases old_or_deg hv (by omega) hg with g₀|g₀
  · have := hv _ f₀;have := hv _ g₀;omega
  · exact ⟨⟨f,f₀,by omega⟩,via_order hf hg (by omega) (by decide) (by decide)⟩
  · exact ⟨⟨g,g₀,by omega⟩,via_order hf hg (by omega) (by decide) (by decide)⟩
  omega

lemma Via.represent (run : Via V m n W) (hv : Cap V k) (hk : k < m+n)
    (hp : p ∈ W) (hm : p.Monic) (hd : p.natDegree = m+n) :
    ∃ f ∈ V, ∃ g ∈ V, f.Monic ∧ g.Monic ∧ f.natDegree = m ∧ g.natDegree = n ∧
      p-f*g ∈ V := by
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := run
  exact ⟨f,hf,g,hg,mf,mg,df,dg,high_rep hv hp (by omega) hm (mf.mul mg)⟩

end
end MultiplicationBudget.ABCCommon
