import WeaveIncidence

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [Fintype B] {e : B → Finset C}

def Detects (d : Inc e → ℤ) (F R : ℤ) :=
  (∀ i, 2 ≤ d i) ∧ 0 < R ∧
    ∀ L, R ≤ L → L ≤ F*R → ∀ s : Set C,
      CurveArises d (Within colorOf s) L ↔ ∃ b, ↑(e b) ⊆ s

theorem hypergraph {F : ℤ} (hf : 1 ≤ F) (he : ∀ b, 1 < (e b).card) :
    ∃ (d : Inc e → ℤ) (R : ℤ), Detects d F R := by
  obtain ⟨d,R,hp,hr,h⟩ := specified hf (fun i : Inc e => i.fst) colorOf (secondVertex he)
  exact ⟨d,R,hp,hr,fun L hl hu s => (h L hl hu s).trans (fullEdge he s)⟩

theorem hiddenLabel {F R : ℤ} (hf : 1 ≤ F) {d : Inc e → ℤ} (hd : Detects d F R)
    (he : ∀ b, 1 < (e b).card) (c : C) :
    ¬CurveArises d (Within colorOf {c}) (F*R) := by
  have hr : R ≤ F*R := by nlinarith [hd.2.1]
  intro hc
  obtain ⟨b,hb⟩ := (hd.2.2 _ hr (le_refl _) _).mp hc
  obtain ⟨x,hx,hne⟩ := exists_mem_ne (he b) c
  exact hne (hb hx)

theorem sharpEdge {F R : ℤ} (hf : 1 ≤ F) {d : Inc e → ℤ} (hd : Detects d F R)
    {b : B} (he : ∀ a, ¬(e a : Set C) ⊂ (e b : Set C)) :
    CurveArises d (Within colorOf ↑(e b)) R ∧
      ∀ s : Set C, s ⊂ ↑(e b) → ¬CurveArises d (Within colorOf s) (F*R) := by
  have hr : R ≤ F*R := by nlinarith [hd.2.1]
  refine ⟨(hd.2.2 _ (le_refl _) hr _).mpr ⟨b,Set.Subset.rfl⟩,?_⟩
  intro s hs h
  obtain ⟨a,ha⟩ := (hd.2.2 _ hr (le_refl _) _).mp h
  exact he a ⟨ha.trans hs.1,fun hz => hs.2 (hz.trans ha)⟩

end
end FiniteHodge
