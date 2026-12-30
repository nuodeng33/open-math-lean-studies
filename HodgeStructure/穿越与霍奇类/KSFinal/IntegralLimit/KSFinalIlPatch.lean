import KSFinalIlShift

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

/-- The chain can contain torsion subgroups. -/
def OnSlice (P : ℕ → AddSubgroup M) (S : Finset ι) (k : ℕ)
    (f : Finset ι → M) : Prop :=
  ∃ g, Expr P g ∧ ∀ J ⊆ S, J.card = k → g J = f J

lemma Expr.erase (hf : Expr P f) (u : ι) : Expr P (fun J ↦ f (J.erase u)) := by
  induction hf with
  | const hc => exact .const hc
  | sub _ _ ih jk => exact .sub ih jk
  | @mask P f a _ ih =>
    by_cases h : a = u
    · subst a
      simpa [gate] using (Expr.const (ι := ι) (P := P) ((P 0).zero_mem))
    have hm := Expr.mask (P := P) a ih
    unfold gate at hm
    simpa [gate, h] using hm

theorem OnSlice.low (h : Antitone P) (hu : u ∈ S) (hf : Tests P S (k+1) f)
    (hs : 2*(k+1) ≤ S.card)
    (hbase : OnSlice P (S.erase u) (k+1) f)
    (ih : ∀ g : Finset ι → M, Tests (shift P) (S.erase u) k g →
          OnSlice (shift P) (S.erase u) k g) :
    OnSlice P S (k+1) f := by
  obtain ⟨g,hg,hgf⟩ := hbase
  have hz : NullSlice (S.erase u) (k+1) (fun J ↦ f J - g J) :=
    fun J hj hc ↦ sub_eq_zero.mpr (hgf J hj hc).symm
  obtain ⟨l,hl,hle⟩ := ih _ (low_shift (hf.sub (hg.tests h)) hu hz hs)
  refine ⟨_, hg.add (.mask u (hl.erase u)), ?_⟩
  intro J hj hc
  by_cases huj : u ∈ J
  · have hk : (J.erase u).card = k := by
      have := card_erase_add_one huj
      omega
    have he := hle _ (erase_subset_erase u hj) hk
    rw [branch, insert_erase huj] at he
    simp [gate, huj, he]
  · have hsub : J ⊆ S.erase u :=
      fun _ hx ↦ mem_erase.mpr ⟨by intro h'; exact huj (h' ▸ hx), hj hx⟩
    simp [gate, huj, hgf J hsub hc]

theorem OnSlice.high (h : Antitone P) (hu : u ∈ S) (hf : Tests P S (k+1) f)
    (hs : S.card ≤ 2*(k+1))
    (hbase : OnSlice P (S.erase u) k (branch u f))
    (ih : ∀ g : Finset ι → M, Tests (shift P) (S.erase u) (k+1) g →
          OnSlice (shift P) (S.erase u) (k+1) g) :
    OnSlice P S (k+1) f := by
  obtain ⟨g,hg,hgf⟩ := hbase
  have hz : NullSlice (S.erase u) k (branch u fun J ↦ f J - g (J.erase u)) := by
    intro J hj hc
    have hn : u ∉ J := fun h' ↦ notMem_erase _ _ (hj h')
    simp [branch, erase_insert hn, hgf J hj hc]
  have hg' : Expr P (fun J ↦ g (J.erase u)) := hg.erase u
  obtain ⟨l,hl,hle⟩ := ih _ (high_shift (hf.sub (hg'.tests h)) hu hz hs)
  have hl' := hl.relax (Q := P) (fun i ↦ h (Nat.le_succ i))
  refine ⟨_, hg'.add (hl'.sub (.mask u hl)), ?_⟩
  intro J hj hc
  by_cases huj : u ∈ J
  · have hk : (J.erase u).card = k := by
      have := card_erase_add_one huj
      omega
    have he := hgf _ (erase_subset_erase u hj) hk
    rw [branch, insert_erase huj] at he
    simp [gate, huj, he]
  · have hsub : J ⊆ S.erase u :=
      fun _ hx ↦ mem_erase.mpr ⟨by intro h'; exact huj (h' ▸ hx), hj hx⟩
    simp [gate, huj, hle J hsub hc]

end IntegralLimit
end KSFinal
