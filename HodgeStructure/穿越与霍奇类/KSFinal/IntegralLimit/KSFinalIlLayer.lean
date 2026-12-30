import KSFinalIlAtoms

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

lemma Expr.constant (h : Antitone P) (hzero : P 1 = ⊥) (hf : Expr P f) :
    ∃ c ∈ P 0, ∀ J, f J = c := by
  induction hf with
  | @const Q c hc => exact ⟨c,hc,fun _ ↦ rfl⟩
  | @sub Q f g _ _ ih jk =>
    obtain ⟨x,hx,he⟩ := ih h hzero
    obtain ⟨y,hy,hf⟩ := jk h hzero
    exact ⟨x-y, (Q 0).sub_mem hx hy, fun J ↦ congrArg₂ (· - ·) (he J) (hf J)⟩
  | @mask Q g u hg _ =>
    refine ⟨0,(Q 0).zero_mem,?_⟩
    intro J
    have he : g J ∈ Q 1 := hg.val (shift_anti h) J
    rw [hzero, AddSubgroup.mem_bot] at he
    simp [gate,he]

theorem top_recovery (h : Antitone P) (hzero : P 1 = ⊥) (hf : Tests P S k f) :
    ∃ c ∈ P 0, ∀ J ⊆ S, J.card = k → f J = c := by
  obtain ⟨g,hg,hgf⟩ := (integer_slice h).mp hf
  obtain ⟨c,hc,he⟩ := hg.expr.constant h hzero
  exact ⟨c,hc,fun J hj hk ↦ (hgf J hj hk).symm.trans (he J)⟩

theorem top_zero (hzero : P 0 = ⊥) (hf : Tests P S k f) : NullSlice S k f := by
  intro J hj hk
  have he := hf.eval hj hk
  rwa [hzero, AddSubgroup.mem_bot] at he

/-- The shift from number of differences to number of intact symplectic pairs. -/
def paired (Q : ℕ → AddSubgroup M) (k i : ℕ) := Q (k-i)

lemma paired_anti {Q : ℕ → AddSubgroup M} (hq : Monotone Q) (k : ℕ) :
    Antitone (paired Q k) := fun _ _ hij ↦ hq (Nat.sub_le_sub_left hij k)

theorem paired_recovery {Q : ℕ → AddSubgroup M} (hq : Monotone Q) :
    Tests (paired Q k) S k f ↔
    ∃ g, Polynomial (paired Q k) g ∧ ∀ J ⊆ S, J.card = k → g J = f J :=
  integer_slice (paired_anti hq k)

end IntegralLimit
end KSFinal
