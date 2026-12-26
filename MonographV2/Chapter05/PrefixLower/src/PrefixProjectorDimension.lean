import DropUnion.SemiDimensionCore
import DropUnion.PolyRowsCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
open Matrix Set StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MultiplicationBudget.DropUnion
open scoped Matrix.Norms.Elementwise
namespace MF25.PrefixFreedom
noncomputable section
abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ
variable {n k h : ℕ}
def Represents (B : Mat n k) (P : Mat n n) : Prop :=
  P.transpose=P ∧ P*B=B ∧ ∃ Q : Mat k n, P=B*Q
theorem represents_unique {B : Mat n k} {P R : Mat n n}
    (hp : Represents B P) (hr : Represents B R) : P=R := by
  obtain ⟨hpT,hpB,Q,hQ⟩ := hp
  obtain ⟨hrT,hrB,S,hS⟩ := hr
  have hPR : P*R=R := by rw [hS,←Matrix.mul_assoc,hpB]
  have hRP : R*P=P := by rw [hQ,←Matrix.mul_assoc,hrB]
  have he:=congrArg Matrix.transpose hPR
  simp only [Matrix.transpose_mul,hrT,hpT] at he
  exact hRP.symm.trans he
lemma pmap_entry {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E→Mat n k} (hf : PMap f) (i:Fin n) (j:Fin k) : IsPoly (fun x=>f x i j) :=
  ((PMap.proj j).comp ((PMap.proj i).comp hf)).scalar
lemma pmap_transpose {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E→Mat n k} (hf : PMap f) : PMap (fun x=>(f x).transpose) := by
  apply pmap_pi; intro j; apply pmap_real_pi; intro i; exact pmap_entry hf i j
lemma pmap_matmul {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E→Mat n k}
    {q : ℕ} {g : E→Mat k q} (hf : PMap f) (hg : PMap g) : PMap (fun x=>f x*g x) := by
  apply pmap_pi; intro i; apply pmap_real_pi; intro j
  change IsPoly (fun x=>∑ l : Fin k, f x i l*g x l j)
  exact IsPoly.sum Finset.univ fun l _=>(pmap_entry hf i l).mul (pmap_entry hg l j)
def projectGraph (B : (Fin h→ℝ)→Mat n k) : Set ((Fin h→ℝ)×Mat n n) :=
  {z | Represents (B z.1) z.2}
def projectFamily (B : (Fin h→ℝ)→Mat n k) : Set (Mat n n) :=
  (LinearMap.snd ℝ (Fin h→ℝ) (Mat n n)) '' projectGraph B
theorem graph_semi {B : (Fin h→ℝ)→Mat n k} (hB : PMap B) : Semi (fun z=>z∈projectGraph B) := by
  let E := (Fin h→ℝ)×Mat n n
  have ht : Semi (fun z:E=>z.2.transpose=z.2) := semi_eq (pmap_transpose PMap.snd) PMap.snd
  have hm : Semi (fun z:E=>z.2*B z.1=B z.1) := semi_eq (pmap_matmul PMap.snd (hB.comp PMap.fst)) (hB.comp PMap.fst)
  have hfac : Semi (fun z:E×Mat k n=>z.1.2=B z.1.1*z.2) :=
    semi_eq (PMap.snd.comp PMap.fst) (pmap_matmul (hB.comp (PMap.fst.comp PMap.fst)) PMap.snd)
  exact ht.and (hm.and hfac.exists_vector)
theorem graph_dimension {B : (Fin h→ℝ)→Mat n k} (hB : PMap B) :
    Semi (fun P=>P∈projectFamily B) ∧ dimension (projectFamily B)≤h := by
  have sg:=graph_semi hB
  refine ⟨semi_image sg (PMap.linear (LinearMap.snd ℝ (Fin h→ℝ) (Mat n n))),?_⟩
  have hu : ∀ u : Fin h→ℝ, {P : Mat n n | (u,P)∈projectGraph B}.Subsingleton := by
    intro u P hp R hr;exact represents_unique hp hr
  have hs : Prod.fst '' projectGraph B ⊆ (univ : Set (Fin h→ℝ)) := subset_univ _
  exact (dimension_linear_image_le _ _).trans ((dimension_unique_fiber_le (Semi.const True) sg hs hu).trans (dimension_model_le h _))
theorem represents_exists (B : Mat n k) : ∃ P,Represents B P := by
  classical
  let V := EuclideanSpace ℝ (Fin n)
  let b : Fin k→V := fun j=>WithLp.toLp 2 (B.col j)
  let U : Submodule ℝ V := Submodule.span ℝ (range b)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let P : Mat n n := fun i j=>(U.starProjection (e j)) i
  have hh (x:V) (i:Fin n) : (U.starProjection x) i=∑ j:Fin n, P i j*x j := by
    have hs : (∑ j : Fin n, x j • e j)=x := by
      change (∑ j : Fin n, e.repr x j • e j)=x
      exact e.sum_repr x
    calc
      _ = (U.starProjection (∑ j, x j • e j)) i :=
        congrArg (fun y : V => (U.starProjection y) i) hs.symm
      _ = _ := by
        rw [map_sum]
        simp only [map_smul]
        change (EuclideanSpace.projₗ i) (∑ j : Fin n, x j • U.starProjection (e j)) = _
        rw [map_sum]
        simp only [map_smul,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro j _
        change x j * P i j = P i j * x j
        exact mul_comm _ _
  have hsym : P.transpose=P := by
    ext i j
    change (U.starProjection (e i)) j = (U.starProjection (e j)) i
    have he : inner ℝ (U.starProjection (e i)) (EuclideanSpace.basisFun (Fin n) ℝ j) =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (U.starProjection (e j)) :=
      U.inner_starProjection_left_eq_right (e i) (e j)
    rw [EuclideanSpace.inner_basisFun_real,EuclideanSpace.basisFun_inner] at he
    exact he
  have hfix : P*B=B := by
    ext i j
    change (∑ l:Fin n, P i l*B l j)=B i j
    have hb : b j∈U := Submodule.subset_span ⟨j,rfl⟩
    have hx:=hh (b j) i
    rw [Submodule.starProjection_eq_self_iff.mpr hb] at hx
    simpa [b,Matrix.col] using hx.symm
  have hr (j:Fin n) : ∃ q:Fin k→ℝ, ∑ l, q l • b l=U.starProjection (e j) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (U.starProjection_apply_mem (e j))
  choose q hq using hr
  refine ⟨P,hsym,hfix,fun l j=>q j l,?_⟩
  ext i j
  change P i j=∑ l:Fin k, B i l*q j l
  have he := congrArg (EuclideanSpace.projₗ i) (hq j)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  change (∑ l : Fin k, q j l * B i l) = P i j at he
  simpa only [mul_comm] using he.symm
#print axioms graph_dimension
#print axioms represents_exists
end
end MF25.PrefixFreedom
