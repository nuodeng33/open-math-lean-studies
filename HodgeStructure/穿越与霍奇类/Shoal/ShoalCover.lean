import ShoalRow

namespace LocalArity
open Finset
noncomputable section
variable {R ι : Type*} [CommRing R] [Fintype ι] {M I : Ideal R} {r : ℕ}

def relations (z : ι → R) (I : Ideal R) : Submodule R (ι → R) where
  carrier := {t | read z t ∈ I}
  zero_mem' := by simp [read]
  add_mem' := by
    intro x y hx hy
    have he : read z (x+y) = read z x + read z y := by
      simp [read,add_mul,sum_add_distrib]
    change read z (x+y) ∈ I
    rw [he]
    exact I.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change read z (c • x) ∈ I
    rw [read_mul]
    exact I.mul_mem_left _ hx

def branches (M I : Ideal R) (r : ℕ) : Prop :=
  ∃ L : List (Ideal R), L.length ≤ r ∧ (∀ J ∈ L, branch M J) ∧
    ∀ a : R, (∀ J ∈ L, a ∈ J) → ∃ s ∉ M, s*a ∈ I

theorem many (hM : M.IsMaximal) (z : ι → R) (S : Finset ι)
    (L : List (Ideal R)) (hl : ∀ J ∈ L, branch M J) (hc : L.length < S.card) :
    ∃ u : ι → R, fits S u ∧ (∃ j ∈ S, u j ∉ M) ∧ ∀ J ∈ L, read z u ∈ J := by
  classical
  induction L generalizing S z with
  | nil =>
    obtain ⟨j,hj⟩ := card_pos.mp hc
    refine ⟨Pi.single j 1,?_,⟨j,hj,by simpa using hM.isPrime.one_notMem⟩,by simp⟩
    intro i hi
    have : i ≠ j := by rintro rfl; exact hi hj
    simp [this]
  | cons J L ih =>
    rw [List.length_cons] at hc
    have hz := one_more hM (hl J (by simp)) (S := S) (card_pos.mp (by omega)) z
      (fun a : R => ∀ K ∈ L, a ∈ K) (by
        intro i hi y
        exact ih y (S.erase i) (fun K hk => hl K (List.mem_cons_of_mem _ hk))
          (by rw [card_erase_of_mem hi]; omega))
    obtain ⟨u,hf,hu,hj,hk⟩ := hz
    refine ⟨u,hf,hu,fun K h => ?_⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact hj
    · exact hk K h

theorem local_relation (hM : M.IsMaximal) (hh : branches M I r) (z : ι → R)
    (S : Finset ι) (hc : r < S.card) :
    ∃ u ∈ relations z I, fits S u ∧ ∃ j ∈ S, u j ∉ M := by
  obtain ⟨L,hn,hl,hb⟩ := hh
  obtain ⟨u,hf,⟨j,hj,hu⟩,hr⟩ := many hM z S L hl (lt_of_le_of_lt hn hc)
  obtain ⟨s,hs,he⟩ := hb (read z u) hr
  refine ⟨s • u,?_,?_,j,hj,hM.isPrime.mul_notMem hs hu⟩
  · change read z (s • u) ∈ I
    rwa [read_mul]
  · intro i hi
    rw [Pi.smul_apply,hf i hi,smul_zero]

theorem arity (h : ∀ M : Ideal R, M.IsMaximal → branches M I r) (z : ι → R) :
    localRows (relations z I) (r+1) = relations z I :=
  short_rows fun M hM => local_relation hM (h M hM) z

end
end LocalArity
