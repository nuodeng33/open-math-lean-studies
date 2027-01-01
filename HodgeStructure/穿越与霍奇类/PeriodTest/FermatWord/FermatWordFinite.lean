import FermatWordDrop

namespace FermatWord
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem slice_finite (V : I → J → ℤ) (c : I → ℚ) (b : ℝ)
    (ih : ∀ (U : I → J → ℤ) (e : I → ℚ), (active U).card < (active V).card →
      (residue U e b).Finite) (h : I → ℤ) (r : ℚ) :
    {x ∈ residue V c b | row V h ≠ 0 ∧ dot h x = (r:ℝ)}.Finite := by
  classical
  by_cases hz : row V h = 0
  · simp [hz]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  apply (ih _ (shift V c (row V h) j (r - along h c)) (drops V h j hj)).subset
  rintro x ⟨⟨⟨y,hy⟩,hx⟩,_,hr⟩
  rw [hy] at hr
  exact ⟨⟨_,hy.trans (cut_chart V c h j hj r y hr)⟩, hx⟩

theorem residue_finite (V : I → J → ℤ) (c : I → ℚ) (b : ℝ) :
    (residue V c b).Finite := by
  classical
  suffices full : ∀ n : ℕ, ∀ (U : I → J → ℤ) (e : I → ℚ),
      (active U).card = n → (residue U e b).Finite from full _ V c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U e hn
    by_cases hs : (residue U e b).Nonempty
    · by_cases hu : (active U).Nonempty
      · obtain ⟨y,hy⟩ := violate U e b hu hs
        obtain ⟨T,ft,h,N,hb⟩ := small_freq U e b y hy
        let A (i : T) (r : ℚ) := {x ∈ residue U e b |
           row U (h i) ≠ 0 ∧ dot (h i) x = (r:ℝ)}
        have h1 (i : T) (r : ℚ) : (A i r).Finite :=
          slice_finite U e b (fun X d hd => ih _ (hd.trans_eq hn) X d rfl) (h i) r
        have h2 : (⋃ i, ⋃ r ∈ values (h i) N, A i r).Finite :=
          Set.finite_iUnion (fun i => (values_finite _ _).biUnion (fun r _ => h1 i r))
        apply h2.subset
        intro x hx
        have hm := hx
        obtain ⟨⟨z,hz⟩,d,_,a,_,ha,_,he⟩ := hm
        obtain ⟨i,hi,hN⟩ := hb a ha z (he.symm.trans hz)
        apply Set.mem_iUnion.mpr
        refine ⟨i,Set.mem_iUnion₂.mpr ⟨freq a (h i),small_value a (h i) N hN,hx,hi,?_⟩⟩
        rw [he,freq_dot]
      · have hZ (i : I) (j : J) : U i j = 0 := by
          by_contra hnz
          exact hu ⟨j, (active_iff _ _).mpr ⟨i,hnz⟩⟩
        apply (Set.finite_singleton (origin e)).subset
        rintro x ⟨⟨y,hy⟩,_⟩
        rw [Set.mem_singleton_iff,hy]
        funext i
        simp [chart,ray,dot,hZ]
    · exact (Set.not_nonempty_iff_eq_empty.mp hs) ▸ Set.finite_empty

end
end FermatWord
