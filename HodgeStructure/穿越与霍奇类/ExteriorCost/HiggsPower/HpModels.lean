import HpTable
import Mathlib.Tactic.Tauto

namespace HiggsPower

def Eligible (d e : ℕ) : Prop := 0 < e ∧ ∃ n : ℕ, 0 < n ∧ n*d=12*e ∧ Whole e n d

theorem testModel (d e : ℕ) (he : 0 < e) :
    Eligible d e ↔ d ∈ sizes ∧ d ∣ 12*e := by
  constructor
  · rintro ⟨_,n,hn,h,w⟩
    exact ⟨(orbit _ _ _ he hn h).mp w,n,by rw [Nat.mul_comm d n,h]⟩
  · rintro ⟨p,n,h⟩
    have hn : 0 < n := by by_contra z; rw [show n=0 by omega,Nat.mul_zero] at h; omega
    have h' : n*d=12*e := by rw [Nat.mul_comm,h]
    exact ⟨he,n,hn,h',(orbit _ _ _ he hn h').mpr p⟩

theorem smallCover (d : ℕ) :
    d ∈ sizes ↔ Eligible d 5 ∨ Eligible d 6 ∨ Eligible d 7 := by
  rw [testModel _ 5 (by decide),testModel _ 6 (by decide),testModel _ 7 (by decide)]
  constructor
  · intro h
    have f : d ∣ 12*5 ∨ d ∣ 12*6 ∨ d ∣ 12*7 := by
      simp only [sizes,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide
    tauto
  · tauto

end HiggsPower
