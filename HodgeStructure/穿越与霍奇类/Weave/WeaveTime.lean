import WeaveMinimum

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [DecidableEq B]

def Timed (b : I → B) (f : I → C) (K : ℤ)
    (d : I × Bool → ℤ) (R : ℤ) : Prop :=
  0 < R ∧ (∀ i, 2 ≤ d i) ∧
    ∀ s : Set C, ∀ L : ℤ, L ≤ K*R →
      (CurveArises d (Within (tag f) s) (L+1) ↔
        ∃ i, (∀ j, b j = b i → f j ∈ s) ∧ R*(2*copies b (b i)) ≤ L)

theorem precise {H K : ℤ} [DecidableEq I] (b : I → B) (f : I → C)
    (hk : 0 < K) (hg : 4*K < H) :
    Timed b f K (fees H (table (side b))) (rate H (table (side b)).length) := by
  have hp := (rates hk hg (table (side b)).length).1
  refine ⟨hp,fun i => (parameters hk hg (twoBound (side b)) i).1,?_⟩
  intro s L hl
  constructor
  · rintro ⟨t,ht,he,hc⟩
    obtain ⟨h0,h1,h2⟩ := (exactShort (side b) hk hg hl t).mp ⟨he,by omega⟩
    obtain ⟨i,hi,hu⟩ := oneFullGroup f ht h0 h1
    exact ⟨i,hi,(mul_le_mul_of_nonneg_left hu hp.le).trans h2⟩
  · rintro ⟨i,hi,hc⟩
    have h := (exactShort (side b) hk hg hl (witness b (b i))).mpr
      ⟨zeroTotal _ _,straight _ _,by rw [twiceCopies];exact hc⟩
    exact ⟨_,witnessUses b f s i hi,h.1,Int.lt_add_one_iff.mpr h.2⟩

theorem timeTable {K : ℤ} (b : I → B) (f : I → C) (hk : 0 < K) :
    ∃ d R, Timed b f K d R := by
  classical
  exact ⟨_,_,precise (H:=4*K+1) b f hk (by omega)⟩

end
end FiniteHodge
