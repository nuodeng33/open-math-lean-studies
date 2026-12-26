module

public import RankCompetition.NR01.RefinedResidue
public import RankCompetition.NR01.RefinedSymbols

/-!
Lift stationary digit tests to rectangles. The smaller polygon
test is taken twice, and the last side is covered on its own.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

abbrev Labels (t m r : ℕ) := (Fin t × ZMod m) ⊕ (Fin r × Bool) ⊕ Bool

variable [NeZero q] (g : Gray q t) (C : Symbols m q) (B : Screen q r)

def grid (g : Gray q t) (C : Symbols m q) (B : Screen q r) (n : ℕ) : Family n (Labels t m r) where
  row i
    | .inl (a,p) => i.val+1 < n ∧ g.word i.val a = g.word (i.val+1) a ∧
        p ∉ C.use (g.word i.val a)
    | .inr (.inl (a,_)) => i.val+1 < n ∧ B.family.row (slot q i.val) a
    | .inr (.inr _) => i.val+1 = n
  col j
    | .inl (a,p) => p ∈ C.use (g.word j.val a)
    | .inr (.inl (a,_)) => B.family.col (slot q j.val) a
    | .inr (.inr _) => j.val+1 ≠ n ∧ j.val ≠ 0

theorem grid_valid (hn : 3 ≤ n) (i j : Fin n) (a : Labels t m r)
    (h : (grid g C B n).hits i j a) : slack n i j ≠ 0 := by
  rw [Ne,zero_iff hn]
  intro hij
  rcases a with ⟨b,p⟩|⟨b,f⟩|f
  · change (i.val+1 < n ∧ g.word i.val b = g.word (i.val+1) b ∧
      p ∉ C.use (g.word i.val b)) ∧ p ∈ C.use (g.word j.val b) at h
    obtain ⟨⟨hi,he,hw⟩,hp⟩ := h
    apply hw
    rcases hij with hx|hx|hx
    · rwa [hx]
    · rwa [he,hx]
    omega
  · change (i.val+1 < n ∧ B.family.row (slot q i.val) b) ∧ B.family.col (slot q j.val) b at h
    apply (B.hit _ _).mp ⟨b,h.1.2,h.2⟩
    rcases hij with hx|hx|hx
    · rw [hx];exact .inl rfl
    · rw [← hx]; exact succ_slot _
    omega
  change i.val+1 = n ∧ j.val+1 ≠ n ∧ j.val ≠ 0 at h
  unfold incident at hij
  omega

theorem grid_double (hn : 3 ≤ n) (ht : n ≤ q^t) :
    Double (grid g C B n) (slack n) := by
  refine ⟨grid_valid g C B hn,?_⟩
  intro i j hh
  have hx : ¬ incident i j := (zero_iff hn _ _).not.mp hh
  by_cases hi : i.val+1 < n
  · by_cases ha : incident (slot q i.val) (slot q j.val)
    · obtain ⟨a,he,hne⟩ := g.stationary (hi.trans_le ht) (j.isLt.trans_le ht)
        (fun e => hx (.inl e)) (fun e => hx (.inr (.inl e))) (slot_cases ha)
      obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (C.apart hne.symm)
      exact ⟨.inl (a,u),.inl (a,v),by simp [huv],
        ⟨⟨hi,he,(mem_sdiff.mp hu).2⟩,(mem_sdiff.mp hu).1⟩,
        ⟨hi,he,(mem_sdiff.mp hv).2⟩,(mem_sdiff.mp hv).1⟩
    obtain ⟨a,h₁,h₂⟩ := (B.hit _ _).mpr ha
    exact ⟨.inr (.inl (a,false)),.inr (.inl (a,true)),by simp,
      ⟨⟨hi,h₁⟩,h₂⟩,⟨hi,h₁⟩,h₂⟩
  have hlast : i.val+1 = n ∧ j.val+1 ≠ n ∧ j.val ≠ 0 := by unfold incident at hx;omega
  exact ⟨.inr (.inr false),.inr (.inr true),by simp,hlast,hlast⟩

end RankCompetition.NR01.Refined
