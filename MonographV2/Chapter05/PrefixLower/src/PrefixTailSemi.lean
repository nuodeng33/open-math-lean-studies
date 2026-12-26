import PrefixGround
import DropUnion.PolyRowsCore
import DoubleRecover
import StructureCompetition.SemiGeometry.Interior

/-! The actual cut-constrained coefficient image is semialgebraic. All products
past the cut are free to vary. The test on the cut compares whole subspaces,
without choosing a basis for the register space. -/

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.DropUnion
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open MF25.DoubleOrbit.Chart (pack coords_pack pack_bound pack_coords)
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1800000
namespace MF25.PrefixFreedom.Projection
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k b d m r : ℕ} {s : Set E} {A : Set CutMat} {V : Space ℝ}

abbrev Rows (n : ℕ) := Fin n → ℝ
def space (g : Fin n → ℝ[X]) : Space ℝ := Submodule.span ℝ (Set.range g)
def combination (g : Fin n → ℝ[X]) (w : Rows n) : ℝ[X] := ∑ i, w i • g i

lemma in_space (g : Fin n → ℝ[X]) (p : ℝ[X]) :
    p∈space g ↔ ∃ w : Rows n, combination g w=p :=
  Submodule.mem_span_range_iff_exists_fun ℝ

lemma cap {g : Fin n → ℝ[X]} (h : ∀ i, (g i).natDegree≤d) (w : Rows n) :
    (combination g w).natDegree≤d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_smul_le ..).trans (h i)

lemma polynomial_combination {g : E → Fin n → ℝ[X]}
    (hg : ∀ i, IsPolyRows (fun x => g x i)) {w : E → Rows n} (hw : PMap w) :
    IsPolyRows (fun x => combination (g x) (w x)) := by
  intro j
  simp only [combination,finsetSum_coeff,smul_eq_C_mul,coeff_C_mul]
  exact IsPoly.sum Finset.univ fun i _ => (((PMap.proj i).comp hw).scalar).mul (hg i j)

lemma vector_mem {g : E → Fin n → ℝ[X]}
    (hg : ∀ i, IsPolyRows (fun x => g x i)) (hc : ∀ x i, (g x i).natDegree≤d)
    {y : E → Rows (r+1)} (hy : PMap y) :
    Semi (fun x => pack (y x)∈space (g x)) := by
  let f := fun z : E × Rows n => combination (g z.1) z.2
  have hf : IsPolyRows f :=
    polynomial_combination (g:=fun z : E × Rows n => g z.1)
      (fun i j => (hg i j).comp PMap.fst) PMap.snd
  have hq : IsPolyRows (fun z : E × Rows n => pack (y z.1)) := by
    intro i
    by_cases hi : i < r+1
    · have he (z : E × Rows n) : (pack (y z.1)).coeff i = y z.1 ⟨i,hi⟩ :=
        congrFun (coords_pack (y z.1)) ⟨i,hi⟩
      simp only [he]
      exact ((PMap.proj _).comp (hy.comp PMap.fst)).scalar
    have he (z : E × Rows n) : (pack (y z.1)).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt ((pack_bound _).trans_lt (by omega))
    simp only [he]
    exact IsPoly.const _
  have test : Semi (fun z : E × Rows n => ∀ i ∈ Finset.range (d+r+1),
      (f z).coeff i = (pack (y z.1)).coeff i) :=
    Semi.all_finset _ (p:=fun i z => (f z).coeff i = (pack (y z.1)).coeff i)
      fun i _ => (hf i).eq (hq i)
  apply test.exists_vector.congr
  intro x
  rw [in_space]
  apply exists_congr
  intro w
  constructor
  · intro hit
    ext i
    by_cases hi : i<d+r+1
    · exact hit i (Finset.mem_range.mpr hi)
    rw [coeff_eq_zero_of_natDegree_lt ((cap (hc x) w).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((pack_bound _).trans_lt (by omega))]
  · intro eq i _
    exact congrArg (fun p : ℝ[X] => p.coeff i) eq

lemma rep_iff {g : Fin n → ℝ[X]} (hc : ∀ i, (g i).natDegree≤16) (P : CutMat) :
    CutRep (space g) P ↔
      ∀ y : Rows 17, pack y∈space g ↔ ∃ w : Rows 17, P.mulVecLin w = y := by
  constructor
  · intro rep y
    rw [rep,show coords17 (pack y) = y from coords_pack y,and_iff_right (pack_bound y)]
    rfl
  · intro h p
    have hd : p∈space g → p.natDegree≤16 := by
      intro hp
      obtain ⟨w,rfl⟩ := (in_space g p).mp hp
      exact cap hc w
    constructor
    · intro hp
      refine ⟨hd hp,(h (coords17 p)).mp ?_⟩
      rwa [show pack (coords17 p)=p from pack_coords p (hd hp)]
    · rintro ⟨le,mem⟩
      have hit := (h (coords17 p)).mpr mem
      rwa [show pack (coords17 p)=p from pack_coords p le] at hit

lemma test_cut {g : E → Fin n → ℝ[X]}
    (hA : Semi (fun P => P∈A))
    (hg : ∀ i, IsPolyRows (fun x => g x i)) (hc : ∀ x i, (g x i).natDegree≤2^k) :
    Semi (fun x => k=4 → ∃ P∈A, CutRep (space (g x)) P) := by
  by_cases eq : k=4
  · subst k
    let B := (E × CutMat) × Rows 17
    have ht : Semi (fun z : B => pack z.2∈space (g z.1.1)) :=
      vector_mem (d:=16) (r:=16) (g:=fun z : B => g z.1.1)
        (fun i j => (hg i j).comp (PMap.fst.comp PMap.fst)) (fun z => hc z.1.1) PMap.snd
    have hP : PMap (fun z : B × Rows 17 => z.1.1.2) :=
      PMap.snd.comp (PMap.fst.comp PMap.fst)
    have hu : PMap (fun z : B × Rows 17 => z.1.1.2.mulVecLin z.2) := by
      apply pmap_real_pi
      intro i
      change IsPoly (fun z : B × Rows 17 => ∑ j, z.1.1.2 i j * z.2 j)
      exact IsPoly.sum Finset.univ fun j _ =>
        ((PMap.proj j).comp ((PMap.proj i).comp hP)).scalar.mul
          ((PMap.proj j).comp PMap.snd).scalar
    have hm : Semi (fun z : B => ∃ w, z.1.2.mulVecLin w=z.2) :=
      (semi_eq hu (PMap.snd.comp PMap.fst)).exists_vector
    have hr : Semi (fun z : E × CutMat => CutRep (space (g z.1)) z.2) :=
      (ht.iff hm).forall_vector.congr fun z => (rep_iff (hc z.1) z.2).symm
    exact (Semi.const _).imp (((hA.preimage PMap.snd).and hr).exists_vector)
  exact (Semi.const True).congr fun _ => iff_of_true trivial fun he => (eq he).elim

/-- A computation with at most m further products and a condition on the
space used by product five. -/
def suffix (A : Set CutMat) (k : ℕ) (V : Space ℝ) (p : ℝ[X]) : ℕ → Prop
  | 0 => p∈V
  | j+1 => p∈V ∨ ((k=4 → ∃ P∈A, CutRep V P) ∧
      ∃ f∈V, ∃ g∈V, suffix A (k+1) (adjoin V (f*g)) p j)

lemma append_space (g : Fin n → ℝ[X]) (p : ℝ[X]) :
    space (Fin.cons p g) = adjoin (space g) p := by
  have h : Set.range (Fin.cons p g) = insert p (Set.range g) := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Set.mem_insert p _
      | succ i => exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,rfl⟩
  rw [space,h,Submodule.span_insert,adjoin,space,sup_comm]

lemma semi_suffix {g : E → Fin n → ℝ[X]} (hA : Semi (fun P => P∈A))
    (hg : ∀ i, IsPolyRows (fun x => g x i)) (hc : ∀ x i, (g x i).natDegree≤2^k)
    {y : E → Rows (r+1)} (hy : PMap y) (m : ℕ) :
    Semi (fun x => suffix A k (space (g x)) (pack (y x)) m) := by
  induction m generalizing E n k with
  | zero =>
    simp only [suffix]
    exact vector_mem hg hc hy
  | succ j ih =>
    simp only [suffix]
    refine (vector_mem hg hc hy).or ((test_cut hA hg hc).and ?_)
    let T := (E × Rows n) × Rows n
    let q : T → E := fun x => x.1.1
    have hq : PMap q := PMap.fst.comp PMap.fst
    let Z : T → Fin n → ℝ[X] := fun x => g (q x)
    have hz : ∀ i, IsPolyRows (fun x => Z x i) := fun i l => (hg i l).comp hq
    let u : T → ℝ[X] := fun x => combination (Z x) x.1.2
    let v : T → ℝ[X] := fun x => combination (Z x) x.2
    have hu : IsPolyRows u := polynomial_combination hz (PMap.snd.comp PMap.fst)
    have hv : IsPolyRows v := polynomial_combination hz PMap.snd
    let W : T → Fin (n+1) → ℝ[X] := fun x => Fin.cons (u x * v x) (Z x)
    have hw : ∀ i, IsPolyRows (fun x => W x i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact isPolyRows_mul hu hv
      | succ i => exact hz i
    have hb : ∀ x i, (W x i).natDegree≤2^(k+1) := by
      intro x i
      rw [pow_succ]
      cases i using Fin.cases with
      | zero =>
        exact (natDegree_mul_le ..).trans ((Nat.add_le_add
          (cap (hc (q x)) x.1.2) (cap (hc (q x)) x.2)).trans (by omega))
      | succ i => exact (hc (q x) i).trans (by omega)
    have step := ih hw hb (hy.comp hq)
    apply step.exists_vector.exists_vector.congr
    intro x
    simp only [W,append_space,u,v,Z,q]
    constructor
    · rintro ⟨c,d,h⟩
      exact ⟨_,(in_space _ _).mpr ⟨c,rfl⟩,_,(in_space _ _).mpr ⟨d,rfl⟩,h⟩
    · rintro ⟨f,hf,v',hv',h⟩
      obtain ⟨c,rfl⟩ := (in_space _ _).mp hf
      obtain ⟨d,rfl⟩ := (in_space _ _).mp hv'
      exact ⟨c,d,h⟩
end
end MF25.PrefixFreedom.Projection
