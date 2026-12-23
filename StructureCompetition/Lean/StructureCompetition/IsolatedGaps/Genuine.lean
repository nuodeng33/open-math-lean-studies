module

public import StructureCompetition.IsolatedGaps.FreeHeads

/-! The union of all genuine prefix products and their permitted promotions is thin in the ambient space. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

lemma param_H : Rows (fun x => (fromHead x).H) := by
  have h (i : Fin 8) : IsPoly (fun x : HeadSpace => x i) := (PMap.proj i).scalar
  have a (j : ℕ) := Rows.fixed (E := HeadSpace) (X^j)
  exact (a 8).add (((((((a 6).scale (h 2)).add ((a 5).scale (h 3))).add
    ((a 4).scale (h 4))).add ((a 3).scale (h 5))).add ((a 2).scale (h 6))).add
    ((Rows.fixed X).scale (h 7)))

lemma param_L : Rows (fun x => (fromHead x).L) :=
  (Rows.fixed (X^4)).add (((Rows.fixed (X^2)).scale (PMap.proj 0).scalar).add
    ((Rows.fixed X).scale (PMap.proj 1).scalar))

lemma param_real (l : Level) : Rows (fun x => realProduct (fromHead x) l) := by
  simp only [product_eq]
  exact (param_H.pow _).mul (param_L.pow _)

theorem var_actual (l : Level) : VariableReg (fun x => actual l (fromHead x)) :=
  (var_old (P := fromHead) l param_H param_L).extend (param_real l)
    ⟨l.degree,fun x => (product_block (fromHead x) l).degree.le⟩

lemma semi_free (l : Level) (n d : ℕ) : Semi (fun x => x ∈ saturate d (FreeRead l n)) := by
  apply semi_saturate
  let T := VectorAt d × HeadSpace
  have hv : VariableReg (fun x : T => actual l (fromHead x.2)) := (var_actual l).pull PMap.snd
  have ht := semi_output n hv (m := l.degree) (fun x => actual_bound _ _)
    (make_rows.pull (PMap.fst (E := VectorAt d) (F := HeadSpace))) (make_short.pull Prod.fst)
  refine ht.exists_vector.congr ?_
  intro x
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨fromHead u,hu⟩
  rintro ⟨P,hp⟩
  obtain ⟨u,rfl⟩ := arbitrary_prefix P
  exact ⟨u,hp⟩

def genuine (m : Level) : Set (VectorAt m.degree) :=
  {x | ∃ l : Level, l.budget ≤ m.budget ∧ x ∈ saturate m.degree (FreeRead l (m.budget-l.budget))}

theorem semi_genuine (m : Level) : Semi (fun x => x ∈ genuine m) :=
  Semi.some_finite (p := fun l x => l.budget ≤ m.budget ∧
    x ∈ saturate m.degree (FreeRead l (m.budget-l.budget)))
    fun l => (Semi.const _).and (semi_free l _ _)

theorem genuine_thin (m : Level) : Thin (genuine m) := by
  apply thin_of_dependent (semi_genuine m)
  rintro _ ⟨l,_,p,hp,_,_,a,b,_,rfl⟩
  exact free_dependence l m hp a b

theorem genuine_scale {m : Level} {x : VectorAt m.degree} (hx : x ∈ genuine m)
    {a : ℝ} (ha : a ≠ 0) : a • x ∈ genuine m := by
  obtain ⟨l,hl,h⟩ := hx
  refine ⟨l,hl,saturated_scale ?_ ha h⟩
  rintro p ⟨P,V,hv,hp⟩
  exact ⟨P,V,hv,mul_C_mem _ hp⟩

end

end StructureCompetition.IsolatedGaps
