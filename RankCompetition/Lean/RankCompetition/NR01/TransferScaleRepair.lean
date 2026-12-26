module

public import RankCompetition.NR01.TransferScaleFrame
public import RankCompetition.NR01.TransferScaleSwap

/-! Apply the private-profile recovery theorem to a block of
three, keeping every other term fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ} {X : Fin r → Term n} {B : Finset (Fin r)}

def Preserves (X Y : Fin r → Term n) :=
  ∀ l, (∀ i, (Y l).u i = 0 ↔ (X l).u i = 0) ∧ ∀ j, (Y l).v j = 0 ↔ (X l).v j = 0

lemma patch (h : Gives X) (φ : Fin 3 ≃ ↥B)
    (hh : Replacement n (block X B) (uFrame X φ) (vFrame X φ)) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ (∀ l ∈ B, Regular 1 (Y l)) ∧ ∀ l ∈ Bᶜ, Y l = X l := by
  obtain ⟨u,v,hm,hu,hv⟩ := hh
  let T : Fin 3 → Term n := fun l =>
    ⟨u l,v l,fun i => (hu l i).1.1,fun j => (hv l j).1.1⟩
  let Y : Fin r → Term n := fun l => if hl : l ∈ B then T (φ.symm ⟨l,hl⟩) else X l
  have ht (l) : Y (φ l) = T l := by simp [Y,(φ l).property]
  have he (l) (hl : l ∈ Bᶜ) : Y l = X l := by simp [Y,mem_compl.mp hl]
  have hb : block X B = block Y B := by
    rw [hm,assemble Y φ]
    have h₁ : uFrame Y φ = u := funext fun l => by unfold uFrame;rw [ht]
    have h₂ : vFrame Y φ = v := funext fun l => by unfold vFrame;rw [ht]
    rw [h₁,h₂]
    rfl
  have hy : Gives Y := by
    intro i j
    rw [← sum_add_sum_compl B,← block_sum h B,hb]
    exact congrArg (_ + ·) (sum_congr rfl fun l hl => by rw [he l hl])
  have hy' (l : Fin r) (hl : l ∈ B) : ∃ m, (φ m).val = l :=
    ⟨φ.symm ⟨l,hl⟩,congrArg Subtype.val (φ.apply_symm_apply _)⟩
  refine ⟨Y,hy,?_,?_,he⟩
  · intro l
    by_cases hl : l ∈ B
    · obtain ⟨m,rfl⟩ := hy' l hl
      rw [ht]
      exact ⟨fun i => (hu m i).1.2,fun j => (hv m j).1.2⟩
    rw [he l (mem_compl.mpr hl)]
    simp
  intro l hl
  obtain ⟨m,rfl⟩ := hy' l hl
  rw [ht]
  exact fun i j => (hu m i).2.mul (hv m j).2

theorem repair (hn : 3 ≤ n) (h : Gives X) (hm : Exact n r) (hb : B.card = 3)
    (hc : 2*Incidence.room (r-3) < n)
    (hr : ∀ l ∈ Bᶜ, Regular 1 (X l)) :
    ∃ Y, Gives Y ∧ Preserves X Y ∧ ∀ l, Regular 1 (Y l) := by
  obtain ⟨φ,hφ⟩ := first hn h hb hc
  have hh : Replacement n (block X B) (uFrame X φ) (vFrame X φ) := by
    have hn' : 0 < n := by omega
    have h₀ := block_known h hn' hr
    have h₁ := block_rank hn h hm hb
    have hu (l i) : 0 ≤ uFrame X φ l i := (X (φ l)).un i
    have hv (l i) : 0 ≤ vFrame X φ l i := (X (φ l)).vn i
    rcases hφ with ⟨s,hs,ht⟩|⟨s,hs,ht⟩
    · exact private_row hn' _ _ (assemble X φ) h₁ h₀ hu hv hs ht
    exact private_column hn' _ _ (assemble X φ) h₁ h₀ hu hv hs ht
  obtain ⟨Y,hY,hp,hq,he⟩ := patch h φ hh
  refine ⟨Y,hY,hp,fun l => ?_⟩
  by_cases hl : l ∈ B
  · exact hq l hl
  rw [he l (mem_compl.mpr hl)]
  exact hr _ (mem_compl.mpr hl)

end RankCompetition.NR01.Transfer.Scale
