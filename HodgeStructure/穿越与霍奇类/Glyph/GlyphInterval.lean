import GlyphMatrix

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

theorem enlarge {m : I → ℤ} {s : Set I} {L R : ℤ} (hl : L ≤ R)
    (h : Arises m s L) : Arises m s R := by
  obtain ⟨t,ht,h0,hc⟩ := h
  exact ⟨t,ht,h0,hc.trans_le hl⟩

variable {J : Type*} [Fintype J]

omit [Fintype I] in
theorem toRows (v : I → J → ℚ) (hv : ∀ i, v i ≠ 0) :
    ∀ i, ∃ a ∈ rows v, a i ≠ 0 := by
  intro i
  by_contra! h
  exact hv i (funext fun j => h _ ((rowMem _ _).mpr ⟨j,rfl⟩))

def Interval (m : I → ℤ) (v : I → J → ℚ) (C F : ℤ) :=
  (∀ i, 1 ≤ m i) ∧ 0 < C ∧
    ∀ L, C ≤ L → L ≤ F*C → ∀ s : Set I,
      Arises m s L ↔ ¬LinearIndependent ℚ (fun i : s => v i)

theorem intervalForAll {F : ℤ} (hf : 1 ≤ F) (v : I → J → ℚ) (hv : ∀ i, v i ≠ 0) :
    ∃ (m : I → ℤ) (C : ℤ), Interval m v C F := by
  obtain ⟨m,C,hp,hc,he⟩ := rationalSupports hf (toRows v hv)
  refine ⟨m,C,hp,hc,?_⟩
  intro L hl hu s
  rw [← matrixDep]
  exact ⟨fun h => (he s).2 (enlarge hu h), fun h => enlarge hl ((he s).1 h)⟩

def Circuit (v : I → J → ℚ) (s : Set I) :=
  ¬LinearIndependent ℚ (fun i : s => v i) ∧
  ∀ u : Set I, u ⊂ s → LinearIndependent ℚ (fun i : u => v i)

omit [Fintype J] in
theorem mustUseAll {F C : ℤ} {v : I → J → ℚ} {m : I → ℤ}
    {s : Set I} (hf : 1 ≤ F) (hi : Interval m v C F) (hc : Circuit v s) :
    Arises m s C ∧ ∀ u : Set I, u ⊂ s → ¬Arises m u (F*C) := by
  have hl : C ≤ F*C := by nlinarith [hi.2.1]
  refine ⟨(hi.2.2 C (le_refl _) hl s).mpr hc.1,?_⟩
  intro u hu he
  exact (hi.2.2 (F*C) hl (le_refl _) u).mp he (hc.2 u hu)

end
end FiniteHodge
