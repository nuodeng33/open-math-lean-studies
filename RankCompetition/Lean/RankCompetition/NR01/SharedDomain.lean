module

public import RankCompetition.NR01.SharedBatch
public import StructureCompetition.SemiGeometry.Presentations

/-!
Each of the two nonnegative matrices retains its own width-r factorization. At every slot exactly one contribution is nonzero. The source consists only of the two matrices, with their ordinary Euclidean topology. It contains no routing labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

abbrev Split (n j : ℕ) := Data n j × Data n j

def uses (D : Data n j) (r : ℕ) : Prop := Factors (fun i l => D l i) r

def source (n j r : ℕ) : Set (Split n j) := {p |
  uses p.1 r ∧ uses p.2 r ∧ ∀ l,
   (p.1 l ≠ 0 ∧ p.2 l = 0) ∨ (p.1 l = 0 ∧ p.2 l ≠ 0)}

def emit (n j r : ℕ) (p : source n j r) : Data n j := p.val.1 + p.val.2

theorem cont (n j r : ℕ) : Continuous (emit n j r) :=
  continuous_subtypeVal.fst.add continuous_subtypeVal.snd

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {I J : Type*} {f : E → I → J → ℝ}

theorem atPair (h : PMap f) (i : I) (j : J) :
    IsPoly (fun x => f x i j) :=
  ((PMap.proj j).comp ((PMap.proj i).comp h)).scalar

theorem nonnegative [Finite I] [Finite J] (h : PMap f) :
    Semi (fun x => ∀ i j, 0 ≤ f x i j) :=
  Semi.all_finite (p := fun i x => ∀ j, 0 ≤ f x i j) fun i =>
    Semi.all_finite (p := fun j x => 0 ≤ f x i j) fun j =>
      (IsPoly.const 0).le (atPair h i j)

end

theorem uses_semi (n j r : ℕ) : Semi (fun D : Data n j => uses D r) := by
  let U := Fin n → Fin r → ℝ
  let V := Fin r → Slot n j → ℝ
  let T := Data n j × U × V
  have ha : PMap (fun z : T => z.2.1) := PMap.fst.comp PMap.snd
  have hb : PMap (fun z : T => z.2.2) := PMap.snd.comp PMap.snd
  have hc : Semi (fun z : T =>
      ∀ i l, z.1 l i = ∑ k, z.2.1 i k * z.2.2 k l) :=
    Semi.all_finite (p:=fun (i : Fin n) (z : T) => ∀ l, z.1 l i = ∑ k, z.2.1 i k * z.2.2 k l) fun i =>
      Semi.all_finite (p:=fun (l : Slot n j) (z : T) => z.1 l i = ∑ k, z.2.1 i k * z.2.2 k l) fun l =>
        (atPair PMap.fst l i).eq (IsPoly.sum Finset.univ
          (z:=fun k (z : T) => z.2.1 i k * z.2.2 k l)
          (fun k _ => (atPair ha i k).mul (atPair hb k l)))
  refine ((nonnegative ha).and ((nonnegative hb).and hc)).exists_vector.congr ?_
  intro D
  exact ⟨fun ⟨⟨x,y⟩,h⟩ => ⟨x,y,h⟩,fun ⟨x,y,h⟩ => ⟨(x,y),h⟩⟩

theorem data_semi (n j r : ℕ) : Semi (fun z => z ∈ source n j r) := by
  refine ((uses_semi n j r).preimage PMap.fst).and
    (((uses_semi n j r).preimage PMap.snd).and ?_)
  apply Semi.all_finite
  intro l
  have hz : PMap (fun _ : Split n j => (0 : Fin n → ℝ)) := fun a => .const (a 0)
  have ha : Semi (fun p : Split n j => p.1 l = 0) :=
    semi_eq ((PMap.proj l).comp PMap.fst) hz
  have hb : Semi (fun p : Split n j => p.2 l = 0) :=
    semi_eq ((PMap.proj l).comp PMap.snd) hz
  exact (ha.neg.and hb).or (ha.and hb.neg)

theorem diagram (n j r : ℕ) :
    Semi (fun z => z ∈ Diagram (Subtype.val : source n j r → Split n j) (emit n j r)) := by
  let l := LinearMap.fst ℝ (Data n j) (Data n j) + LinearMap.snd ℝ (Data n j) (Data n j)
  exact polynomial_diagram (data_semi n j r) (PMap.linear l)

end RankCompetition.NR01.Shared
