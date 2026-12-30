module

public import LogRank.ChoiceLeafBase
public import LogRank.ChoiceLeafLists

/-! Any rectangle retaining at least one sixteenth on each side contains
a pair of address fibers with a common hard Walsh query. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.ChoiceTree
open JointAddress

variable {s k : ℕ}

private theorem leaf_price (hs : 64 ≤ s) (hk : k ≤ 2^(s-32)) :
    (k:ℝ) < Real.sqrt (Fintype.card (Paths.Bits (2*s)):ℝ)*(3/4-1/2) := by
  have hn : Fintype.card (Paths.Bits (2*s)) = 2^(2*s) := by simp [Paths.Bits,Paths.Word]
  rw [hn,Nat.cast_pow,Nat.cast_ofNat,Nat.mul_comm 2 s,pow_mul,Real.sqrt_sq (by positivity)]
  have h : (2:ℝ)^(s-32+3) ≤ 2^s := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at h
  have hp : (0:ℝ) < 2^(s-32) := by positivity
  linarith only [h,hp,show (k:ℝ) ≤ 2^(s-32) from by exact_mod_cast hk]

theorem leaf_resists (hs : 64 ≤ s) (hk : k ≤ 2^(s-32)) :
    JointAddress.Resists (leaf s) k 4 := by
  intro R S hR hS p F hF
  by_contra! hd
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := leaf_escape (index s)
    (A := misses (index s) p.P 5) (B := misses (index s) p.Q 5)
    (leaf_lists_short hs hk (retain hR)) (leaf_lists_short hs hk (retain hS))
    (fun _ h => misses_bound p.unitP p.boundP (index s) h)
    (fun _ h => misses_bound p.unitQ p.boundQ (index s) h)
  obtain ⟨a,ha⟩ := read_of_miss hx h₁
  obtain ⟨c,hc⟩ := read_of_miss hy h₂
  rw [Equiv.apply_symm_apply] at ha hc
  obtain ⟨G,hG,he⟩ := transport a c (x+y) (show PairBlock.Lift F p.P p.Q k from hF)
  apply (leaf_price hs hk).not_ge
  apply RelayRead.robust (a.unit p.unitP) (c.unit p.unitQ) ha hc
    (Nat.cast_nonneg k) hG (by norm_num : (0:ℝ) ≤ 1/2)
  intro u v
  exact (he u v).trans_le (hd (a.point u) (c.point v))

end LogRank.ChoiceTree
