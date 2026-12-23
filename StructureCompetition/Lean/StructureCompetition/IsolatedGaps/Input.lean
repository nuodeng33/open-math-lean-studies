module

public import StructureCompetition.IsolatedGaps.Convex

/-! Full affine input symmetries of the actual union and its closure. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

def input (d : ℕ) (a b : ℝ) (x : VectorAt d) :=
  coordinates (d+1) ((make x).comp (affine a b))

lemma input_cont (d : ℕ) (a b : ℝ) : Continuous (input d a b) := by
  have hh : Rows (fun x : VectorAt d => (make x).comp (affine a b)) :=
    comp_rows make_rows make_short (Rows.fixed _)
  exact continuous_pi fun i => SemiGeometry.poly_continuous (hh i.val)

variable {d : ℕ} {l : Level} {P : ℝ[X] → Prop} {a : ℝ} {c : ℝ}

lemma input_eval (x : VectorAt d) (ha : a ≠ 0) (b : ℝ) :
    make (input d a b x) = (make x).comp (affine a b) := by
  have hm := make_height x
  exact make_inv (by rw [comp_degree _ ha];omega)

lemma input_inverse (x : VectorAt d) (ha : a ≠ 0) (b : ℝ) :
    input d a⁻¹ (-a⁻¹*b) (input d a b x) = x := by
  rw [input,input_eval x ha,comp_assoc,compose_affine,mul_inv_cancel₀ ha,← mul_assoc a,
    mul_neg,mul_inv_cancel₀ ha,neg_one_mul,neg_add_cancel,affine_id,comp_X,read_make]

lemma saturate_input {x : VectorAt d} (hx : x ∈ saturate d P) (ha : a ≠ 0) (b : ℝ) :
    input d a b x ∈ saturate d P := by
  obtain ⟨p,hp,hd,ht,u,v,hu,rfl⟩ := hx
  refine ⟨p,hp,hd,ht,u*a,u*b+v,mul_ne_zero hu ha,?_⟩
  have he := (comp_degree p hu v).trans hd
  rw [input,make_inv (Nat.lt_succ_of_le he.le),comp_assoc,compose_affine]

lemma thick_input {x : VectorAt l.degree} (hx : x ∈ thick l) (ha : a ≠ 0) (b : ℝ) :
    input l.degree a b x ∈ thick l := by
  cases l
  · exact (Set.notMem_empty _ hx).elim
  · exact (Set.notMem_empty _ hx).elim
  obtain ⟨u,hu,he⟩ := hx
  exact ⟨u,hu,he.trans ⟨a,b,1,ha,one_ne_zero,by rw [input_eval x ha,C_1,one_mul]⟩⟩

lemma added_input {x : VectorAt l.degree} (hx : x ∈ added l) (ha : a ≠ 0) (b : ℝ) :
    input l.degree a b x ∈ added l := by
  cases l
  · exact (Set.notMem_empty _ hx).elim
  · exact (Set.notMem_empty _ hx).elim
  exact saturate_input hx ha b

lemma augmented_input {x : VectorAt l.degree} (hx : x ∈ augmented l c) (ha : a ≠ 0) (b : ℝ) :
    input l.degree a b x ∈ augmented l c := by
  rcases hx with ((h|h)|⟨m,hm,h⟩)|h
  · exact .inl (.inl (.inl (saturate_input h ha b)))
  · exact .inl (.inl (.inr (added_input h ha b)))
  · exact .inl (.inr ⟨m,hm,saturate_input h ha b⟩)
  exact .inr (thick_input h ha b)

theorem affine_closed {x : VectorAt l.degree} (ha : a ≠ 0) (b : ℝ) :
    input l.degree a b x ∈ closure (augmented l c) ↔ x ∈ closure (augmented l c) := by
  constructor
  · intro hx
    have he := map_mem_closure (input_cont l.degree a⁻¹ (-a⁻¹*b)) hx
      (t := augmented l c) (fun _ h => augmented_input h (inv_ne_zero ha) _)
    rwa [input_inverse x ha b] at he
  exact fun hx => map_mem_closure (input_cont _ _ _) hx (fun _ h => augmented_input h ha _)

end

end StructureCompetition.IsolatedGaps
