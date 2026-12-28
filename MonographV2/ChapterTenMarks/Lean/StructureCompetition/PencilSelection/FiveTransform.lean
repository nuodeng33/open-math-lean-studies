module

public import StructureCompetition.PencilSelection.FiveImage

/-!
# Free translations, output scaling and dilation of the closed image

PENCIL-SELECTION.md §4. Preserve the same-degree output restriction
through each transformation. Intermediate products remain unrestricted.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

theorem polynomial_array {E ι : Type} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {f : E → ι → ℝ} (h : ∀ i, IsPoly (fun x => f x i)) : PMap f := by
  classical
  have he : f = fun x => ∑ i, f x i • (Pi.single i 1 : ι → ℝ) := by
    ext x j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact PMap.sum _ (z := fun i x => f x i • (Pi.single i 1 : ι → ℝ))
    fun i _ => PMap.smul (h i) (PMap.const _)

def changeFive (a t : ℝ) (x : FiveVector) : FiveVector := fun k =>
  ∑ j ∈ Finset.range (24-k.val+1),
    ((j+k.val).choose k.val:ℝ)*(a*fiveEntry x (j+k.val))*t^j

def scaleFive (r : ℝ) (x : FiveVector) : FiveVector := fun k => r^(24-k.val)*x k

variable {p : ℝ[X]} {a t r : ℝ}

theorem changeFive_rows (a t : ℝ) (hd : p.natDegree ≤ 24) :
    changeFive a t (fiveRows p) = fiveRows (taylor t (C a*p)) := by
  funext k
  change _ = (taylor t (C a*p)).coeff k.val
  rw [translated_row ((natDegree_C_mul_le _ _).trans hd)]
  simp only [changeFive,five_entry_rows hd,coeff_C_mul]

theorem scaleFive_rows (hr : r ≠ 0) (p : ℝ[X]) :
    scaleFive r (fiveRows p) = fiveRows (dilate r 24 p) := by
  funext k
  exact (dilate_coeff hr (by omega : k.val ≤ 24) p).symm

theorem changeFive_poly (a t : ℝ) : PMap (changeFive a t) := by
  refine polynomial_array fun k => ?_
  unfold changeFive
  refine IsPoly.sum _ (z := fun j x =>
    ((j+k.val).choose k.val:ℝ)*(a*fiveEntry x (j+k.val))*t^j) ?_
  exact fun j _ => ((IsPoly.const _).mul ((IsPoly.const a).mul (five_entry_poly _))).mul (.const _)

theorem changeFive_closed (ha : a ≠ 0) (t : ℝ) {x : FiveVector} (hx : x ∈ closure fiveImage) :
    changeFive a t x ∈ closure fiveImage := by
  have ht : Continuous (changeFive a t) := continuous_pi fun j =>
    polynomial_continuous ((changeFive_poly a t) (LinearMap.proj (φ := fun _ : Fin 25 => ℝ) j))
  apply map_mem_closure ht hx
  rintro _ ⟨p,hd,⟨V,hV,hp⟩,rfl⟩
  exact ⟨_,by rw [natDegree_taylor,natDegree_C_mul ha,hd],
    ⟨_,hV.translate t,Submodule.mem_map_of_mem (mul_C_mem a hp)⟩,(changeFive_rows a t hd.le).symm⟩

theorem scaleFive_closed (hr : r ≠ 0) {x : FiveVector} (hx : x ∈ closure fiveImage) :
    scaleFive r x ∈ closure fiveImage := by
  apply map_mem_closure (show Continuous (scaleFive r) by unfold scaleFive;fun_prop) hx
  rintro _ ⟨p,hd,⟨V,hV,hp⟩,rfl⟩
  obtain ⟨S,hs,hm⟩ := hV.dilated r
  exact ⟨_,(dilate_degree hr 24 p).trans hd,⟨S,hs,hm 24 _ hp⟩,(scaleFive_rows hr p).symm⟩

end
end StructureCompetition.PencilSelection
