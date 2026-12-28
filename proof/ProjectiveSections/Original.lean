module

public import ProjectiveSections.Pair

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module Polynomial IsLocalRing

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K}
  {P : Route K} {n b i : ℕ} {v : ℕ → K[X]} {D : Finset ℕ}

/-- Both original ranks can be read on any integral pivot table
of the current prefix. In particular no trdeg equality is needed. -/
theorem original_rank (valid : P.Valid b n) (hi : i < n) (h : Table O (P.V i) D v) :
    2*D.card ≤ P.loss ⊤ i + joint (P.freeze ⊤ i)
      (coordinates D (P.f i)) (coordinates D (P.g i)) := by
  let S := P.freeze ⊤ i
  let x := coordinates D (P.f i)
  let y := coordinates D (P.g i)
  have : FiniteDimensional K (S.map (atPoly (P.f i))) := (valid.bound_first hi ⊤).finite
  have : FiniteDimensional K ((S ⊓ (atPoly (P.f i)).ker).map (atPoly (P.g i))) :=
    (valid.bound_second hi ⊤).finite
  have rank := image_pair S (atPoly (P.f i)) (atPoly (P.g i))
  have le : finrank K ↥(S.map ((atPoly (P.f i)).prod (atPoly (P.g i)))) ≤ joint S x y := by
    apply image_le
    intro d hd eq
    have hx : ∀ j, d (x j) = 0 := congrFun (congrArg Prod.fst eq)
    have hy : ∀ j, d (y j) = 0 := congrFun (congrArg Prod.snd eq)
    have first : vary d (P.f i) = 0 := by
      apply h.known (valid.preserve hi.le hd (valid.gate i hi).left)
      exact fun j hj => (coeff_vary ..).trans (hx ⟨j,hj⟩)
    have second : vary d (P.g i) = 0 := by
      apply h.known (valid.preserve hi.le hd (valid.gate i hi).right)
      exact fun j hj => (coeff_vary ..).trans (hy ⟨j,hj⟩)
    exact Prod.ext first second
  rw [rank] at le
  have card := h.dim.symm.trans (history_dim (valid.history hi.le))
  rw [card,←valid.loss_eq hi ⊤]
  exact Nat.add_le_add_left le _

omit [CharZero K] in
lemma original_nonzero {p : K[X]} (tab : Table O (P.V i) D v)
    (hp : p ∈ P.V i) (nz : p ≠ 0) : ∃ j, coordinates D p j ≠ 0 := by
  by_contra! all
  exact nz (tab.known hp (fun j hj => all ⟨j,hj⟩))

end
end MultiplicationBudget.ProjectiveSections
