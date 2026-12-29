module

public import LogRank.RootTableFinish

/-! Optimize over actual representations and then over the finite family of subsets. No compactness of the feature spaces is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

def scores (f : X → Y → Bool) (u : ℕ) (t : ℝ) : Set ℝ :=
  {x | ∃ (I : Type) (_ : Fintype I) (z : Matrix Y I ℝ) (T : Finset Y),
    Realizes f u z T ∧ T.Nonempty ∧ score z t T = x}

def high (f : X → Y → Bool) (u : ℕ) (t : ℝ) := sSup (scores f u t)

variable [Nonempty X]

omit [Fintype Y] in
theorem Realizes.low (h : Realizes f u z T) (hT : T.Nonempty) :
    1 ≤ value z T := RootSelect.one hT h.norm

omit [Fintype Y] in
theorem Realizes.pos (h : Realizes f u z T) : Positive z T :=
  fun _ hs hn => zero_lt_one.trans_le ((h.sub hs).low hn)

theorem Realizes.bound (h : Realizes f u z T) (hT : T.Nonempty) (ht : 0 ≤ t) :
    score z t T ≤ log (Fintype.card Y) := by
  have hh := mul_nonneg ht (Real.log_nonneg (h.low hT))
  exact (sub_le_self _ hh).trans
    (log_le_log (StatePick.card_pos hT) (by exact_mod_cast card_le_univ T))

omit [Fintype I] in
theorem bounded (f : X → Y → Bool) (u : ℕ) (ht : 0 ≤ t) :
    BddAbove (scores f u t) := by
  refine ⟨log (Fintype.card Y),?_⟩
  rintro x ⟨I,_,z,T,h,hT,rfl⟩
  exact h.bound hT ht

theorem highest (h : Realizes f u z T) (hT : T.Nonempty) (ht : 0 ≤ t) :
    score z t T ≤ high f u t :=
  le_csSup (bounded _ _ ht) ⟨I,inferInstance,z,T,h,hT,rfl⟩

structure Candidate (f : X → Y → Bool) (u : ℕ) (t : ℝ) (z : Matrix Y I ℝ)
    (T : Finset Y) : Prop where
  valid : Realizes f u z T
  inhabited : T.Nonempty
  stable : Good z t T
  close : high f u t - t*log 2 < score z t T

variable [Nonempty Y]
omit [Fintype I] in
theorem attain (f : X → Y → Bool) (u : ℕ) (ht : 0 < t) :
    ∃ (I : Type) (_ : Fintype I) (z : Matrix Y I ℝ) (T : Finset Y),
      Candidate f u t z T := by
  obtain ⟨z,hz,_⟩ := initial (f := f) le_rfl u
  have hn : (scores f u t).Nonempty :=
    ⟨score z t univ,_,inferInstance,z,univ,hz,univ_nonempty,rfl⟩
  have hv := mul_pos ht (Real.log_pos (by norm_num : (1:ℝ) < 2))
  obtain ⟨_,⟨I,_,w,S,hw,hs,rfl⟩,hk⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ hv)
  let U := S.powerset.filter fun V => V.Nonempty
  have hp : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩
  obtain ⟨T,h₀,h⟩ := exists_max_image U (score w t) ⟨S,hp⟩
  obtain ⟨ha,hT⟩ := mem_filter.mp h₀
  have hi := mem_powerset.mp ha
  exact ⟨I,inferInstance,w,T,hw.sub hi,hT,fun W hv hh =>
    h W (mem_filter.mpr ⟨mem_powerset.mpr (hv.trans hi),hh⟩),hk.trans_le (h S hp)⟩

end LogRank.RootTable
