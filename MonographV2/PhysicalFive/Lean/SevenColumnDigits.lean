import SevenActualJets

/-! A simultaneous nonnegative encoding of the 39 directional derivatives.
The extra bound is propagated through every operation. At the root it
ensures the column digits can be extracted without a carry. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

namespace Columns

def radix : ℕ := 2^256

theorem radix_pos : 0 < radix := by decide +kernel

def digit (x i : ℕ) := (x / radix^i) % radix

def Holds (i x b : ℕ) (c : K) : Prop :=
  ∃ l a r : ℕ, x = l + radix^i*a + radix^(i+1)*r ∧
    radix*l ≤ b*radix^i ∧ a ≤ b ∧ (a:K) = c

namespace Holds
variable {i x y b d : ℕ} {c e : K}

theorem zero : Holds i 0 0 0 :=
  ⟨0,0,0,by simp,by simp,le_rfl,by simp⟩

theorem add (h : Holds i x b c) (k : Holds i y d e) : Holds i (x+y) (b+d) (c+e) := by
  obtain ⟨l,a,r,hx,hl,ha,hc⟩ := h
  obtain ⟨m,f,s,hy,hm,hf,he⟩ := k
  refine ⟨l+m,a+f,r+s,?_,?_,Nat.add_le_add ha hf,?_⟩
  · rw [hx,hy]
    ring
  · rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add hl hm
  rw [Nat.cast_add,hc,he]

theorem mul (h : Holds i x b c) (n : ℕ) : Holds i (n*x) (n*b) ((n:K)*c) := by
  obtain ⟨l,a,r,hx,hl,ha,hc⟩ := h
  refine ⟨n*l,n*a,n*r,?_,?_,Nat.mul_le_mul_left n ha,?_⟩
  · rw [hx]
    ring
  · rw [Nat.mul_left_comm,Nat.mul_assoc]
    exact Nat.mul_le_mul_left n hl
  rw [Nat.cast_mul,hc]

theorem single (i j : ℕ) : Holds i (radix^j) 1 (if j=i then 1 else 0) := by
  rcases lt_trichotomy j i with h|h|h
  · refine ⟨radix^j,0,0,by simp,?_,by decide,by simp [h.ne]⟩
    rw [one_mul,← pow_succ']
    exact Nat.pow_le_pow_right radix_pos h
  · subst j
    exact ⟨0,1,0,by simp,by simp,by decide,by simp⟩
  refine ⟨0,0,radix^(j-(i+1)),?_,by simp,by decide,by simp [h.ne']⟩
  rw [mul_zero,add_zero,zero_add,← pow_add,Nat.add_sub_of_le h]

theorem extract (h : Holds i x b c) (hb : b < radix) : (digit x i : K) = c := by
  obtain ⟨l,a,r,hx,hl,ha,hc⟩ := h
  have hs : 0 < radix^i := pow_pos radix_pos _
  have bl : l < radix^i := by
    have t := hl.trans_lt (Nat.mul_lt_mul_of_pos_right hb hs)
    exact (Nat.mul_lt_mul_left radix_pos).mp t
  have eq : x = l + radix^i*(a+radix*r) := by rw [hx,pow_succ]; ring
  rw [digit,eq,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt bl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha.trans_lt hb),hc]

end Holds
end Columns
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
