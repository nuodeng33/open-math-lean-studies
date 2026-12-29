module

public import LogRank.VolumePiece
public import LogRank.EvasiveWitness

/-! Hereditary local computation yields an exact upper bound on the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

theorem Each.direction (hc : Each g c) :
    Direction g (((bitMatrix g).rank+1)/2) (2^c) := by
  apply direction_of_mono_blocks
  intro S T
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · let _ : Nonempty ↥S := hs.to_subtype
      let _ : Nonempty ↥T := ht.to_subtype
      have hh : Piece (Subtable.cut g S T) c :=
        hc (Function.Embedding.subtype _) (Function.Embedding.subtype _)
      obtain ⟨U,V,hu,hv,z,he⟩ := hh.mono_block
      exact ⟨_,Sparse.ambient_subset U,_,Sparse.ambient_subset V,
        by simpa using hu,by simpa using hv,z,extend_cells he⟩
    exact ⟨S,Subset.rfl,T,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),false,fun _ _ j hj => (ht ⟨j,hj⟩).elim⟩
  exact ⟨S,Subset.rfl,T,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),false,fun i hi => (hs ⟨i,hi⟩).elim⟩

omit [Fintype X] [Fintype Y] in
theorem Each.strip (hc : Each g c) (S : Finset X) : Each (LogRank.strip g S) c :=
  hc.restrict (Function.Embedding.subtype _) (Function.Embedding.refl _)

omit [Fintype X] [Fintype Y] in
theorem Each.reduce (hc : Each g c) : Each (reduced g) c :=
  hc.restrict ⟨representative g,representative_injective g⟩
    ⟨representative (Function.swap g),representative_injective _⟩

theorem Each.cost (hc : Each g c) (hr : (bitMatrix g).rank ≤ r)
    (hp : (bitMatrix g).rank ≤ 2^t+1) : Computes g (t*(c+height r)+3) := by
  induction t generalizing X Y with
  | zero =>
    simp only [pow_zero,zero_mul,zero_add] at hp ⊢
    exact (computes_rank_succ g).weaken (by omega)
  | succ t ih =>
    rw [Nat.succ_mul,Nat.add_comm (t*_ ),add_assoc]
    rw [pow_succ] at hp
    apply (reduced_computes g).mp
    have hd := Each.direction (g := reduced g) hc.reduce
    have hq : ((bitMatrix (reduced g)).rank+1)/2 ≤ (bitMatrix g).rank := by
      rw [reduced_rank]
      omega
    have hw : ((bitMatrix (reduced g)).rank+1)/2 ≤ 2^t+1 := by
      rw [reduced_rank]
      omega
    have ha : 2^c*(r+1) ≤ 2^(c+height r) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (lt_two_height _)
    have hb : 2^(bitMatrix g).rank < 2^(r+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    rcases hd with h|h
    · exact h.compute (Nat.two_pow_pos _) ((row_card g).trans_lt hb) ha _
        (fun S hS => ih (Each.strip hc.reduce S) (le_trans hS (hq.trans hr)) (le_trans hS hw))
    exact (h.compute (Nat.two_pow_pos _) ((column_card g).trans_lt hb) ha _
      (fun S hS => ih (Each.strip (Each.swap hc.reduce) S) (le_trans hS (hq.trans hr)) (le_trans hS hw))).swap

end LogRank.Volume
