import FirstResidue235
import ReflectionTenthCorner31
import PencilTwist.OddTransfer
import Mathlib.Algebra.Field.ZMod

namespace MultiplicationBudget.BReflection.System235
open MF25.ReflectionTenthCorner31
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
variable {K : Type} [Field K] [Algebra (ZMod 31) K]

theorem nonsquare_odd [FiniteDimensional (ZMod 31) K]
    (ho : Odd (Module.finrank (ZMod 31) K)) (c : ZMod 31)
    (hn : ∀ z : ZMod 31, z^2≠c) : ∀ x : K, x^2≠algebraMap (ZMod 31) K c := by
  have hb : PencilTwist.Binary c := by
    intro x y he
    by_cases hy : y=0
    · simp only [hy,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero] at he
      exact ⟨eq_zero_of_pow_eq_zero he,hy⟩
    · exfalso
      apply hn (x/y)
      rw [div_pow,div_eq_iff (pow_ne_zero 2 hy)]
      exact sub_eq_zero.mp he
  intro x hx
  have h := PencilTwist.binary_odd hb ho x 1 (by rw [one_pow,mul_one,hx,sub_self])
  exact one_ne_zero h.2

theorem six_nonsquare [FiniteDimensional (ZMod 31) K]
    (ho : Odd (Module.finrank (ZMod 31) K)) : ∀ x : K, x^2≠6 := by
  simpa only [map_ofNat] using nonsquare_odd ho 6 (by decide +kernel)

theorem three_nonsquare [FiniteDimensional (ZMod 31) K]
    (ho : Odd (Module.finrank (ZMod 31) K)) : ∀ x : K, x^2≠3 := by
  simpa only [map_ofNat] using nonsquare_odd ho 3 (by decide +kernel)

section
variable [CharP K 31]
theorem ordinary_corner [FiniteDimensional (ZMod 31) K]
    (ho : Odd (Module.finrank (ZMod 31) K)) (x : ℕ → K)
    (ha : ∀ u∈orig.take 11, evalSPoly 8 x (unpackSPoly 2502 u)=0)
    (ht : x 2=0) (hc : x 4=0) :
    x 0=0 ∧ x 3=0 ∧ ((x 1=11 ∧ x 6=14 ∧ x 5=0 ∧ x 7=5) ∨
      (x 1=14 ∧ x 6=11 ∧ x 5=5 ∧ x 7=0)) := by
  have hd := te0300b_d_zero x ha
  have h31 : (31 : K)=0 := by simpa using CharP.cast_eq_zero K 31
  have e {u : ℕ} (hu : u∈orig.take 11) (a : List (ℕ × ℕ))
      (he : unpackSPoly 2502 u=a) : evalSPoly 8 x a=0 := by rw [←he,ha _ hu]
  have h0 := e (u:=0x10000008000b00000000000080040000000000004004000000000000000b) (by decide +kernel)
      [(0, 11), (1, 4), (2, 4), (1073741856, 11)] (by decide +kernel)
  norm_num [evalSPoly,evalMKey,hd,ht,hc] at h0
  have h1 := e (u:=0x800000001e000000002008000100000000000880020000000000084005000000000008000c000000000000c016000000000000800200000000000040160000000000000017) (by decide +kernel)
      [(0, 23), (1, 22), (2, 2), (3, 22), (32, 12), (33, 5), (34, 2), (32800, 1), (33554432, 30)] (by decide +kernel)
  norm_num [evalSPoly,evalMKey,hd,ht,hc] at h1
  have h2 := e (u:=0x200000000001e000010002000000100001000000080020000100000004005000010000000000c000000000000c016000000000000800200000000000040160000000000000017) (by decide +kernel)
      [(0, 23), (1, 22), (2, 2), (3, 22), (1073741824, 12), (1073741825, 5), (1073741826, 2), (1073774592, 1), (34359738368, 30)] (by decide +kernel)
  norm_num [evalSPoly,evalMKey,hd,ht,hc] at h2
  have h3 := e (u:=0x2000000000005000010002000000300001000000840020000100000080016000010000000801c000010000000400600001000000000020000008000000005000000002008000300000000200040040000000020000002000000000008801c00000000000840060000000000080002000000000000c00b000000000000800f000000000000400e0000000000000009) (by decide +kernel)
      [(0, 9), (1, 14), (2, 15), (3, 11), (32, 2), (33, 6), (34, 28), (32768, 2), (32769, 4), (32800, 3), (33554432, 5), (1073741824, 2), (1073741825, 6), (1073741826, 28), (1073741856, 22), (1073741857, 2), (1073774592, 3), (34359738368, 5)] (by decide +kernel)
  norm_num [evalSPoly,evalMKey,hd,ht,hc] at h3
  have h4 := e (u:=0x200800000000200001000010800140000100000088014000010000000c0030000000400000016000000000100801b000000000008c0030000000000010008000000000000c00d) (by decide +kernel)
      [(3, 13), (4, 8), (35, 3), (1026, 27), (1048576, 22), (1073741827, 3), (1073741858, 20), (1073742880, 20), (34393292800, 2)] (by decide +kernel)
  norm_num [evalSPoly,evalMKey,hd,ht,hc] at h4
  refine ⟨hd,second_corner (six_nonsquare ho) (x 1) (x 6) (x 3) (x 5) (x 7) ?_ ?_ ?_ ?_ ?_⟩
  · linear_combination 17*h0 - 6*(x 1*x 6+1)*h31
  · linear_combination h1-(x 5+1)*h31
  · linear_combination h2-(x 7+1)*h31
  · linear_combination h3
  · have hp : (2:K) * (x 5*x 7)=0 := by
      rcases h4 with h|h|h <;> rw [h] <;> ring
    linear_combination 16*hp-x 5*x 7*h31
end

#print axioms nonsquare_odd
#print axioms six_nonsquare
#print axioms three_nonsquare
#print axioms ordinary_corner
end
end MultiplicationBudget.BReflection.System235
