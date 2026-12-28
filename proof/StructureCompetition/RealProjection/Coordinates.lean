module

public import StructureCompetition.RealProjection.Quantifiers

/-! Finite polynomial sign tables in any chosen real basis. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open scoped Classical
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι]

theorem coordinate_iff (e : Module.Basis ι ℝ E) (f : E → ℝ) :
    IsPoly f ↔ ∃ p : MvPolynomial ι ℝ,
      ∀ x, f x = MvPolynomial.eval (fun i => e.coord i x) p := by
  constructor
  · intro h
    induction h with
    | const c => exact ⟨MvPolynomial.C c,fun x => (MvPolynomial.eval_C c).symm⟩
    | linear l =>
      refine ⟨∑ i, MvPolynomial.X i * MvPolynomial.C (l (e i)),fun x => ?_⟩
      rw [MvPolynomial.eval_sum]
      conv_lhs => rw [←e.sum_repr x,map_sum]
      simp only [map_smul,smul_eq_mul,MvPolynomial.eval_mul,MvPolynomial.eval_X,
        MvPolynomial.eval_C,Module.Basis.coord_apply]
    | add _ _ h g =>
      obtain ⟨p,hp⟩ := h
      obtain ⟨q,hq⟩ := g
      exact ⟨p+q,fun x => by simp only [hp,hq,map_add]⟩
    | mul _ _ h g =>
      obtain ⟨p,hp⟩ := h
      obtain ⟨q,hq⟩ := g
      exact ⟨p*q,fun x => by simp only [hp,hq,map_mul]⟩
  rintro ⟨p,hp⟩
  rw [show f=fun x => MvPolynomial.eval (fun i => e.coord i x) p from funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C];exact .const _
  | add p q ih jh => simp only [map_add];exact ih.add jh
  | mul_X p i ih => simp only [map_mul,MvPolynomial.eval_X];exact ih.mul (.linear (e.coord i))

def table (S : Finset (PolyRing E)) (x : E) : (↥S → Bool × Bool) :=
  fun p => (decide (0<point x p.val),decide (point x p.val<0))

theorem table_eq (S : Finset (PolyRing E)) (x y : E) :
    table S x = table S y ↔ Agrees S (point x) (point y) := by
  constructor
  · intro h p hp
    have hh := congrFun h ⟨p,hp⟩
    simpa only [table,Prod.mk.injEq,decide_eq_decide,SameSign] using hh
  intro h
  funext p
  simpa only [table,Prod.mk.injEq,decide_eq_decide,SameSign] using h p p.property

theorem finite_table (P : E → Prop) :
    Semi P ↔ ∃ (S : Finset (PolyRing E)) (T : Finset (↥S → Bool × Bool)),
      ∀ x, P x ↔ table S x∈T := by
  constructor
  · rintro ⟨S,h⟩
    let T := Finset.univ.filter (fun z => ∃ y, table S y = z ∧ P y)
    refine ⟨S,T,fun x => ⟨fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl,hx⟩,?_⟩⟩
    intro ht
    obtain ⟨y,he,hy⟩ := (Finset.mem_filter.mp ht).2
    exact (h y x ((table_eq S y x).mp he)).mp hy
  rintro ⟨S,T,h⟩
  exact ⟨S,fun x y he => by rw [h,h,(table_eq S x y).mpr he]⟩

theorem forall_exists {F G : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (P : (E × F) × G → Prop) (h : Semi P) :
    Semi (fun x => ∀ y, ∃ z, P ((x,y),z)) := h.exists_vector.forall_vector

theorem exists_forall (P : (E × ℝ) × ℝ → Prop) (h : Semi P) :
    Semi (fun x => ∃ y, ∀ z, P ((x,y),z)) := h.forall_real.exists_real

end

end StructureCompetition.RealProjection
