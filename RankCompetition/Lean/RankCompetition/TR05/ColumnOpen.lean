module

public import RankCompetition.TR05.Confluent

/-!
Polynomial dependence of the ordinary, mixed and cubic columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable (C : Chart K Q) [Fintype Q]

theorem hess_poly {X : Type} [AddCommGroup X] [Module ℝ X]
    {f g : X → Pt K} (hf : PMap f) (hg : PMap g) (a : Pt K) :
    PMap (fun x => C.hess (f x) (g x) a) := by
  apply poly_pi
  intro q
  exact IsPoly.sum (C.mask q)
    (z:=fun i x => g x i * Chart.d ((C.mask q).erase i) (f x) a)
    fun i _ => (hg (LinearMap.proj i)).mul (poly_d hf (PMap.const a) _)

theorem cubic_poly : PMap (cubic C) := by
  apply poly_pi
  intro q
  exact IsPoly.sum (C.mask q)
    (z:=fun i (x : Pt K × Pt K) => x.2 i * dd ((C.mask q).erase i) x.1 x.2 x.2)
    fun i _ => (PMap.snd (LinearMap.proj i)).mul
      (IsPoly.sum ((C.mask q).erase i)
        (z:=fun j (x : Pt K × Pt K) =>
          x.2 j * Chart.d (((C.mask q).erase i).erase j) x.1 x.2)
        fun j _ => (PMap.snd (LinearMap.proj j)).mul (poly_d PMap.fst PMap.snd _))

theorem tangent_poly (u : Tang K) : PMap (fun x => tangent C x u) :=
  (PMap.smul (IsPoly.const u.1) (C.poly_val PMap.id)).add
    (C.poly_der PMap.id (PMap.const u.2))

theorem doublet_poly (u : Duo K) : PMap (fun x => doublet C x u) :=
  ((tangent_poly C u.1).comp PMap.fst).add
    (hess_poly C PMap.fst PMap.snd u.2.2)

theorem splitpair_poly (u : Duo K) : PMap (fun x => splitpair C x u) :=
  ((tangent_poly C u.1).comp PMap.fst).add
    ((tangent_poly C u.2).comp (PMap.fst.add PMap.snd))

variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]

theorem columns_poly (S : Finset P) (u : Weights P Y K) :
    PMap (fun z : Nodes P Y K => columns C S z u) := by
  simp only [columns_apply]
  apply PMap.add
  · refine PMap.sum univ (z:=fun i (x : Nodes P Y K) => block C S x i (u.1 i)) ?_
    intro i _
    by_cases h : i ∈ S
    · simp only [block,ite_eq_left h]
      exact (doublet_poly C _).comp ((PMap.proj i).comp PMap.fst)
    simp only [block,ite_eq_right h]
    exact (splitpair_poly C _).comp ((PMap.proj i).comp PMap.fst)
  · exact PMap.sum univ (z:=fun i (x : Nodes P Y K) => tangent C (x.2 i) (u.2 i))
      fun i _ => (tangent_poly C _).comp ((PMap.proj i).comp PMap.snd)

theorem good_open [Fintype K] {S : Finset P} {z : Nodes P Y K}
    (h : Good C S z) : General (Good (Y:=Y) C S) :=
  general_injective (augmented C S) (fun u =>
    (columns_poly C S u).prod (PMap.const (marks S u))) (a:=z) h

end RankCompetition.TR05.Confluence
