import PrismClose

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

def sweep (u : I → V) : List I → (I → V)
  | [] => u
  | i :: l => sweep (move g i u) l

def jumps (x : V) (j : I) := g j x - x

theorem sweep_tail {l : List I} (hl : l.Pairwise (· < ·))
    (v : I → V) {u : I → V} (x : V)
    (hnow : ∀ j ∈ l, u j = v j - jumps g x j)
    (hprev : ∀ j, j ∉ l → (∀ i ∈ l, j < i) ∧ u j = -v j + jumps g x j) :
    sweep g u l = -v + jumps g (follow g v x l) := by
  induction l generalizing x u with
  | nil =>
    funext j
    exact (hprev j (by simp)).2
  | cons i l ih =>
    obtain ⟨hlj,hl'⟩ := List.pairwise_cons.mp hl
    have ei : u i = v i - (g i x - x) := hnow i List.mem_cons_self
    let y := (g i).symm (x + v i)
    have ey : g i y = x + v i := LinearEquiv.apply_symm_apply _ _
    have e : hit g i u = y-x := by
      change (g i).symm (u i) = _
      apply (g i).injective
      rw [LinearEquiv.apply_symm_apply,map_sub,ey,ei]
      abel
    rw [sweep,follow]
    apply ih hl' y
    · intro j hj
      have hij := hlj j hj
      simp only [move,Pi.add_apply,e,hnow j (List.mem_cons_of_mem i hj),
        row,hij.ne,hij,ite_true,ite_false,map_sub,jumps]
      abel
    · intro j hj
      by_cases hji : j = i
      · subst j
        refine ⟨hlj,?_⟩
        rw [move_self,e,jumps,ey]
        abel
      · obtain ⟨hprevj,huj⟩ := hprev j (by simp [hji,hj])
        have hji' := hprevj i List.mem_cons_self
        refine ⟨fun k hk => hprevj k (List.mem_cons_of_mem i hk),?_⟩
        simp only [move,Pi.add_apply,huj,e,row,hji'.ne',not_lt_of_ge hji'.le,
          ite_false,map_sub,jumps]
        abel

theorem sweep_eq {l : List I} (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l)
    (v : I → V) : sweep g v l = -v + jumps g (follow g v 0 l) := by
  apply sweep_tail g hl v 0
  · intro j _
    simp [jumps]
  · exact fun j hj => False.elim (hj (hI j))

omit [LinearOrder I] in
theorem path_jumps (x y : V) (l : List I) :
    follow g (jumps g x) (x+y) l = x + follow g 0 y l := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    rw [follow,follow,Pi.zero_apply,add_zero]
    have ee : x + y + jumps g x i = g i x + y := by unfold jumps; abel
    rw [ee,map_add,LinearEquiv.symm_apply_apply,ih]

omit [LinearOrder I] in
theorem projection_eq (x : V) (l : List I) :
    follow g (jumps g x) 0 l = x - follow g 0 x l := by
  have hn := followed_neg g 0 x l
  rw [neg_zero] at hn
  simpa [hn,sub_eq_add_neg] using path_jumps g x (-x) l

theorem infinity_on_jumps {l : List I} (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l)
    (x : V) : sweep g (jumps g x) l = jumps g (-(follow g 0 x l)) := by
  rw [sweep_eq g hl hI,projection_eq]
  funext j
  simp only [Pi.add_apply,Pi.neg_apply,jumps,map_neg,map_sub]
  abel

end Prism
