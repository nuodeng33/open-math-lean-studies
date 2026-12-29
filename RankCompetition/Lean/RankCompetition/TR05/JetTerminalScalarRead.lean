module

public import RankCompetition.TR05.JetTerminalScalarPack
public import RankCompetition.TR05.JetTerminalScalarBand

/-!
Reading the scalar sequence from a relation among the proposed frame columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Scalar

variable {N u k L : ℕ}

def trial (N u k L : ℕ) : Index N u → Fin k × Fin L → ℝ :=
  frame (N:=N) (u:=u) (entries u k) (extra k) (reading N u k L)

theorem read_lt (hn : 1 ≤ N) (u k : ℕ) (j : Fin L) : reading N u k L j < N := by
  unfold reading
  omega

theorem unmarked (hu : 1 ≤ u) (hk : u < k) (hn : k+u ≤ N)
    (i : Fin k) (j : Fin L) (h : j.val ≠ 0 ∨ i.val+1 < k) :
    trial N u k L none (i,j) = 0 := by
  rcases h with hj | hi
  · have hs := shift_ne hu hk hj
    have hb : reading N u k L j ≠ N-1 := by unfold reading; omega
    simp [trial,frame,hb]
  · have hi' : i.val+1 ≠ k := hi.ne
    simp [trial,frame,extra,hi']

theorem shift_below {j : ℕ} (h : base u k j < N*u) : shift u k j < N := by
  by_contra! hn
  exact not_le.mpr h (Nat.mul_le_mul_right u hn)

theorem read_entry (hu : 1 ≤ u) (i : Fin k) (j : Fin L)
    (hb : base u k j.val < N*u) (z : Option (Fin (u-1)) × Fin N) :
    trial N u k L (some z) (i,j) =
      (if code u z = base u k j.val+i.val then 1 else 0) +
      (if i.val+1 < u ∧ code u z = base u k j.val+i.val+k then 1 else 0) := by
  obtain ⟨a,s⟩ := z
  let b := reading N u k L j
  have hh := shift_below hb
  by_cases hs : s.val ≤ b
  · have hg : b-s.val+shift u k j.val = N-1-s.val := by
      unfold b reading at hs ⊢
      omega
    have hw : word (u:=u) a (b-s.val) + base u k j.val = code u (a,s) := by
      dsimp only [word,base,code]
      rw [add_right_comm,← Nat.add_mul,hg]
    have h₁ : word (u:=u) a (b-s.val) = i.val ↔
        code u (a,s) = base u k j.val+i.val := by omega
    have h₂ : word (u:=u) a (b-s.val) = k+i.val ↔
        code u (a,s) = base u k j.val+i.val+k := by omega
    change (if s.val ≤ b then entries u k a (b-s.val) i else 0) = _
    simp only [ite_eq_left hs,entries,h₁,h₂]
  · have hlt : code u (a,s) < base u k j.val := by
      apply (word_lt hu a (N-1-s.val)).trans_le
      apply Nat.mul_le_mul_right
      unfold b reading at hs
      omega
    have h₁ : code u (a,s) ≠ base u k j.val+i.val := by omega
    have h₂ : code u (a,s) ≠ base u k j.val+i.val+k := by omega
    change (if s.val ≤ b then entries u k a (b-s.val) i else 0) = _
    simp [hs,h₁,h₂]

theorem read_relation (hu : 1 ≤ u) (hk : u < k) (hn : k+u ≤ N)
    (f : Index N u → ℝ) (h : ∑ z, f z • trial N u k L z = 0) :
    Equations N u k L (pack N u f) := by
  intro j i hj hb hi hr
  let a : Fin k := ⟨i,hi⟩
  let b : Fin L := ⟨j,hj⟩
  have he := congrFun h (a,b)
  rw [Finset.sum_apply,Fintype.sum_option] at he
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,unmarked hu hk hn a b hr,
    mul_zero,zero_add,read_entry hu a b hb] at he
  exact (pack_split (k:=k) f i (base u k j+i)).symm.trans he

end RankCompetition.TR05.Jet.Terminal.Scalar
