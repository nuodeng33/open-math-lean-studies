module

public import RankCompetition.NR01.GaleFlagCovered
public import RankCompetition.NR01.GaleFlagOddMinor

/-!
# The marked rectangle obstruction when at most one position per side is missing
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Minor

open Gon

variable {n L : ℕ} {p : Pair n 9} {X Y : Fin L → Face} {f g : Fin n ↪ Fin L}

variable [NeZero n] {a b i j : Fin n}

theorem whole.ne (hn : 3 ≤ n) (h : whole X Y g (f a))
    (hx : ∀ z, Labeled p z (X (f z))) (hy : ∀ z, Labeled p.flip z (Y (g z)))
    (hs : ¬Disjoint (X (f a)) (Y (g i))) : G a i ≠ 0 := by
  obtain ⟨u,v,huv,hu,hv⟩ := h
  have h₁ := labeled_zero p (hx a) (hy u) hu
  have h₂ := labeled_zero p (hx a) (hy v) hv
  have hn₁ : i ≠ u := fun he => hs (he.symm ▸ hu)
  have hn₂ : i ≠ v := fun he => hs (he.symm ▸ hv)
  intro h₀
  rw [← rev_entry,Cubic.zero_at hn] at h₀ h₁ h₂
  unfold Cubic.incidentAt at h₀ h₁ h₂
  rcases h₀ with e|e <;> rcases h₁ with e'|e' <;> rcases h₂ with e''|e'' <;> grind

variable [NeZero L]

theorem marked_obstruction (hn : 3 ≤ n) (ho : _root_.Odd n) (hc : Nat.Coprime 3 n)
    (hl : L ≤ n+1) (hL : 3 ≤ L)
    (hx : ∀ z, Labeled p z (X (f z))) (hy : ∀ z, Labeled p.flip z (Y (g z)))
    (he : ∀ z, Disjoint (X z) (Y z)) (he' : ∀ z, Disjoint (X (z+1)) (Y z))
    (hab : separate (f a) (f b)) (hij : separate (g i) (g j))
    (h : FullRect (X (f a)) (X (f b)) (Y (g i)) (Y (g j))) : False := by
  have hf := h.single.flat (hx a) (hx b) (hy i) (hy j)
  obtain ⟨k,h₁,h₂,h₃,h₄,_⟩ := h
  have x₁ : (G a i ≠ 0 ∧ G a j ≠ 0) ∨ (G b i ≠ 0 ∧ G b j ≠ 0) := by
    rcases left_whole (g:=g) hl hL he he' hab with H|H
    · exact .inl ⟨H.ne hn hx hy (fun d => disjoint_left.mp d h₁ h₃),
        H.ne hn hx hy (fun d => disjoint_left.mp d h₁ h₄)⟩
    exact .inr ⟨H.ne hn hx hy (fun d => disjoint_left.mp d h₂ h₃),
      H.ne hn hx hy (fun d => disjoint_left.mp d h₂ h₄)⟩
  have y₁ : (G a i ≠ 0 ∧ G b i ≠ 0) ∨ (G a j ≠ 0 ∧ G b j ≠ 0) := by
    rw [Gon.symm a i,Gon.symm b i,Gon.symm a j,Gon.symm b j]
    rcases right_whole (f:=f) hl hL he he' hij with H|H
    · exact .inl ⟨H.ne hn hy hx (fun d => disjoint_left.mp d h₃ h₁),
        H.ne hn hy hx (fun d => disjoint_left.mp d h₃ h₂)⟩
    exact .inr ⟨H.ne hn hy hx (fun d => disjoint_left.mp d h₄ h₁),
      H.ne hn hy hx (fun d => disjoint_left.mp d h₄ h₂)⟩
  have hA : a ≠ b := fun h => hab.1 (congrArg f h)
  have hB : i ≠ j := fun h => hij.1 (congrArg g h)
  rcases x₁ with x|x <;> rcases y₁ with y|y
  · exact odd_nonzero hn ho hc hA.symm hB y.2 x.2 hf.symm
  · exact odd_nonzero hn ho hc hA hB x.1 y.2 hf
  · exact odd_nonzero hn ho hc hA hB y.1 x.2 hf
  exact odd_nonzero hn ho hc hA.symm hB x.1 y.1 hf.symm

theorem if_filled (hn : 3 ≤ n) (ho : _root_.Odd n) (hc : Nat.Coprime 3 n)
    (hl : L ≤ n+1) (hL : 3 ≤ L)
    (hx : ∀ z, Labeled p z (X (f z))) (hy : ∀ z, Labeled p.flip z (Y (g z)))
    (he : ∀ z, Disjoint (X z) (Y z)) (he' : ∀ z, Disjoint (X (z+1)) (Y z))
    {r s t u : Fin L} (hrs : separate r s) (htu : separate t u)
    (h : FullRect (X r) (X s) (Y t) (Y u)) :
    ¬(filled f r ∧ filled f s ∧ filled g t ∧ filled g u) := by
  rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨i,rfl⟩,⟨j,rfl⟩⟩
  exact marked_obstruction hn ho hc hl hL hx hy he he' hrs htu h

end Minor


end RankCompetition.NR01.Gale.Flag
