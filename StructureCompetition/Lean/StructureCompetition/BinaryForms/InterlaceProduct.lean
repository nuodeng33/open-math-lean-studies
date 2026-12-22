module

public import StructureCompetition.BinaryForms.SineJensen

/-! The sharp 2^m bound for the complete interlacing product over the two angular lists. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {m : ℕ} {α ξ : Fin m → ℝ} {b : ℝ}

theorem Interlaced.product [NeZero m] (h : Interlaced b α ξ) :
    ∏ i, ∏ j, 2*|sin (ξ i-α j)| ≤ 2^m := by
  have he (i : Fin m) : ∏ j, 2*|sin (ξ i-α j)|=∏ k, 2*|sin (ξ i-α (i-k))| :=
    ((Equiv.subLeft i).prod_comp (fun j => 2*|sin (ξ i-α j)|)).symm
  simp_rw [he]
  rw [Finset.prod_comm]
  refine (Finset.prod_le_prod₀
    (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)) (fun k _ => h.row k)).trans ?_
  rw [Finset.prod_pow,Fin.prod_univ_eq_prod_range
    (fun j => 2*|sin (arcMean α ξ+j*step m)|) m,sine_progression (Nat.pos_of_ne_zero (NeZero.ne m))]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)) m

variable {S : Finset ℝ} {A : Finset (ℝ × ℝ)}

theorem first_injective (h : A⊆gaps S) :
    Set.InjOn Prod.fst (A : Set (ℝ × ℝ)) :=
  fun _ hu _ hv => (gap_mem.mp (h hu)).unique (gap_mem.mp (h hv))

theorem order_arcs (h : A⊆gaps S) :
    ∃ e : Fin A.card ≃ ↥A, StrictMono (fun i => (e i).val.1) := by
  let T := A.image Prod.fst
  have hc : T.card=A.card := Finset.card_image_of_injOn (first_injective h)
  let f : ↥A → ↥T := fun u => ⟨u.val.1,Finset.mem_image_of_mem _ u.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y he => Subtype.ext (first_injective h x.property y.property (congrArg Subtype.val he))
    rintro ⟨x,hx⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨u,hu⟩,rfl⟩
  let g := Equiv.ofBijective f hf
  let e := (T.orderIsoOfFin hc).toEquiv.trans g.symm
  refine ⟨e,?_⟩
  have he (i : Fin A.card) : (e i).val.1=(T.orderIsoOfFin hc i).val :=
    congrArg Subtype.val (g.apply_symm_apply _)
  exact fun i j hij => by dsimp only;rw [he,he];exact (T.orderIsoOfFin hc).strictMono hij

end
end StructureCompetition.BinaryForms
