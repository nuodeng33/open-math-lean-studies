module

public import RankCompetition.TR05.BandEdge
public import RankCompetition.TR05.ColumnOpen

/-!
Two coefficients per point are visible to the other rows of a split.
The extension lemma applies to an arbitrary injective starting family.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable {I D : Type} [AddCommGroup D] [Module ℝ D] {k : ℕ}

abbrev Jet (K : Type) := Pt K × Pt K
abbrev Local (K : Type) := Tang K × Pt K
abbrev Outer := ℝ × ℝ

variable (C : Chart K Q)

def main (z : Jet K) : Local K →ₗ[ℝ] (Q → ℝ) :=
  (tangent C z.1).coprod (polar C z.1 z.2)

def side (z : Jet K) : Outer →ₗ[ℝ] (Q → ℝ) where
  toFun v := v.1 • C.val z.1 + v.2 • C.der z.1 z.2
  map_add' x y := by simp [add_smul];abel
  map_smul' a x := by simp [smul_add,smul_smul]

theorem main_formula (z : Jet K) (u : Local K) :
    main C z u = tangent C z.1 u.1 + C.hess z.1 z.2 u.2 := rfl

theorem side_formula (z : Jet K) (u : Outer) :
    side C z u = u.1 • C.val z.1 + u.2 • C.der z.1 z.2 := rfl

def rows (A : Jet K → D →ₗ[ℝ] (Q → ℝ)) (s : Finset I) (z : I → Jet K) :
    (s → D) →ₗ[ℝ] (Q → ℝ) where
  toFun w := ∑ i : s, A (z i) (w i)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [smul_sum]

theorem rows_apply (A : Jet K → D →ₗ[ℝ] (Q → ℝ)) (s : Finset I) (z : I → Jet K)
    (u : I → D) : rows A s z (fun i => u i) = ∑ i ∈ s, A (z i) (u i) :=
  sum_subtype s (fun _ => Iff.rfl) (fun i => A (z i) (u i)) |>.symm

theorem rows_poly {A : Jet K → D →ₗ[ℝ] (Q → ℝ)} (s : Finset I)
    (hp : ∀ u, PMap (fun z => A z u)) (w : s → D) :
    PMap (fun z : I → Jet K => rows A s z w) :=
  PMap.sum univ (z:=fun (i : s) (z : I → Jet K) => A (z i) (w i)) fun i _ =>
    (hp _).comp (PMap.proj i.val)

theorem rows_congr {z y : I → Jet K} (A : Jet K → D →ₗ[ℝ] (Q → ℝ))
    {s : Finset I} (he : ∀ i ∈ s, z i = y i) : rows A s z = rows A s y := by
  apply LinearMap.ext
  intro w
  change (∑ i : s, A (z i) (w i)) = ∑ i : s, A (y i) (w i)
  exact sum_congr rfl fun i _ => by rw [he _ i.property]

variable [Fintype K] [Fintype Q]

theorem enlarge [FiniteDimensional ℝ D] {T : D →ₗ[ℝ] (Q → ℝ)}
    (hi : Function.Injective T) {s : Finset I}
    (hd : finrank ℝ D + s.card * 2 ≤ Fintype.card Q) :
    ∃ z : I → Jet K, Function.Injective (T.coprod (rows (side C) s z)) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨0,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
    rintro ⟨w,v⟩ h
    have hv : v = 0 := by funext i; exact False.elim (notMem_empty _ i.property)
    refine Prod.ext (hi ?_) hv
    simpa [hv] using h
  | @insert i s hi' ih =>
    rw [card_insert_of_notMem hi'] at hd
    obtain ⟨z,hz⟩ := ih (by omega)
    obtain ⟨x,v,hfresh⟩ := fresh C hz (by
      simp only [Outer,finrank_prod,finrank_pi_fintype,Finset.sum_const,smul_eq_mul,card_univ,Fintype.card_coe,Module.finrank_self]
      omega)
    let y := Function.update z i (x,v)
    refine ⟨y,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
    rintro ⟨u,w⟩ h
    let a (j : I) : Outer := if hj : j ∈ insert i s then w ⟨j,hj⟩ else 0
    have hw : (fun j : ↥(insert i s) => a j) = w := funext fun j => dite_eq_left j.property
    change T u + rows (side C) (insert i s) y w = 0 at h
    rw [← hw,rows_apply,sum_insert hi',add_left_comm,← rows_apply,
      rows_congr (side C) (z:=y) (y:=z) (s:=s)
        (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi') _ _),
      show y i = (x,v) by simp [y],add_comm] at h
    obtain ⟨he,hb,hc⟩ := hfresh (u,fun j => a j) (a i).1 (a i).2 h
    have hu : u = 0 := congrArg Prod.fst he
    refine Prod.ext hu ?_
    funext j
    change w j = 0
    rw [← hw]
    rcases mem_insert.mp j.property with hj|hj
    · exact (congrArg a hj).trans (Prod.ext hb hc)
    exact congrFun (congrArg Prod.snd he) ⟨j,hj⟩

end RankCompetition.TR05.Confluence.Band
