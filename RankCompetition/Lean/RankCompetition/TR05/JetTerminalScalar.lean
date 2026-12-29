module

public import RankCompetition.TR05.JetTerminalScalarRead
public import RankCompetition.TR05.JetTerminalScalarTriangle

/-!
The terminal projection has a scalar frame whenever its integer capacity suffices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Scalar
variable {N u k L : ℕ}

theorem detect_extra (hk : 0 < k) (hl : 0 < L) (f : Index N u → ℝ)
    (h : ∑ z, f z • trial N u k L z = 0)
    (hf : ∀ z, f (some z) = 0) : f none = 0 := by
  let i : Fin k := ⟨k-1, by omega⟩
  let j : Fin L := ⟨0,hl⟩
  have hi : i.val + 1 = k := by unfold i; simp; omega
  have ha : trial N u k L none (i,j) = 1 := by
    simp [trial,frame,reading,j,shift,extra,hi]
  have he := congrFun h (i,j)
  rw [Finset.sum_apply,Fintype.sum_option] at he
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,ha,mul_one,
    hf,zero_mul,sum_const_zero,add_zero] using he

theorem trial_independent (hu : 1 ≤ u) (hk : u < k) (hn : k+u ≤ N)
    (hm : N*u+1 ≤ k*L) : LinearIndependent ℝ (trial N u k L) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  have hz := (read_relation hu hk hn f h).vanish hu hk hm (pack_zero hu f)
  have hf : ∀ z, f (some z) = 0 :=
    fun z => (pack_value hu f z).symm.trans (hz _)
  have hl : 0 < L := by
    by_contra! hL
    rw [show L = 0 by omega,Nat.mul_zero] at hm
    omega
  rintro (_ | z)
  · exact detect_extra (by omega) hl f h hf
  · exact hf z

end Scalar

open Scalar

theorem hasFrame (N u k L : ℕ) (hu : 1 ≤ u) (hk : u < k) (hn : k+u ≤ N)
    (hm : N*u+1 ≤ k*L) : HasFrame N u k L := by
  refine ⟨lengths u k,entries u k,extra k,reading N u k L,?_,?_,entries_zero hu hk,
    read_lt (by omega) u k,trial_independent hu hk hn hm⟩
  · intro a
    exact Nat.succ_pos _
  · have := total_length hu hk
    omega

end RankCompetition.TR05.Jet.Terminal
