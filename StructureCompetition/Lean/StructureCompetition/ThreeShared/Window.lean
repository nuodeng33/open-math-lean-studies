module

public import StructureCompetition.ThreeShared.Intersection
public import StructureCompetition.PencilSelection.Sequence

/-! Full coefficient windows and the space of limits in moving polynomial subspaces. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

abbrev Window (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def pack (d : ℕ) : ℝ[X] →ₗ[ℝ] Window d where
  toFun f := WithLp.toLp 2 (fun i : Fin (d+1) => f.coeff i.val)
  map_add' f g := by ext i; exact coeff_add f g i.val
  map_smul' a f := by
    ext i
    change (a • f).coeff i.val = a * f.coeff i.val
    rw [smul_eq_C_mul,coeff_C_mul]

abbrev space (d : ℕ) (S : Reg) := S.map (pack d)

def family (d m : ℕ) : Set (Space (Window d)) :=
  {Z | ∃ S, Program initial m S ∧ space d S = Z}

variable {d m : ℕ} {p q : ℝ[X]} {U S : Reg}

theorem pack_injective (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (h : pack d p = pack d q) : p = q := by
  ext j
  by_cases hj : j ≤ d
  · exact congrArg (fun x : Window d => x ⟨j,by omega⟩) h
  rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem space_rank (h : bounded S d) : finrank ℝ (space d S) = finrank ℝ S := by
  rw [space,← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  intro a b he
  exact Subtype.ext (pack_injective (h _ a.property) (h _ b.property) he)

theorem space_order (h : bounded S d) (g : bounded U d) :
    space d S ≤ space d U ↔ S ≤ U := by
  refine ⟨?_,Submodule.map_mono⟩
  intro hs p hp
  obtain ⟨q,hq,he⟩ := Submodule.mem_map.mp (hs
    (Submodule.mem_map.mpr ⟨p,hp,rfl⟩))
  rwa [← pack_injective (g _ hq) (h _ hp) he]

def limits (S : ℕ → Reg) : Reg where
  carrier := {p | Approaches S p}
  zero_mem' := ⟨fun _ => 0,limit_const _,Eventually.of_forall fun n => (S n).zero_mem⟩
  add_mem' := by
    rintro p q ⟨x,hx,h⟩ ⟨y,hy,g⟩
    exact ⟨_,hx.add hy,(h.and g).mono fun n z => (S n).add_mem z.1 z.2⟩
  smul_mem' := by
    rintro a p ⟨x,hx,h⟩
    exact ⟨_,hx.smul (a := fun _ => a) tendsto_const_nhds,h.mono fun n z => (S n).smul_mem a z⟩

theorem limits_mono {S T : ℕ → Reg} (h : ∀ᶠ n in atTop, S n ≤ T n) :
    limits S ≤ limits T := by
  rintro p ⟨x,hx,g⟩
  exact ⟨x,hx,(h.and g).mono fun _ z => z.1 z.2⟩

theorem limits_bound {S : ℕ → Reg} (h : ∀ n, bounded (S n) d) : bounded (limits S) d := by
  rintro p ⟨x,hx,g⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply tendsto_nhds_unique (hx j)
  exact tendsto_const_nhds.congr' (g.mono fun n z =>
    (coeff_eq_zero_of_natDegree_lt ((h n _ z).trans_lt hj)).symm)

theorem packed_limit {x : ℕ → ℝ[X]} (hx : CoeffLimit x p) (d : ℕ) :
    Tendsto (fun n => pack d (x n)) atTop (𝓝 (pack d p)) := by
  have h : Tendsto (fun n (i : Fin (d+1)) => (x n).coeff i.val) atTop
      (𝓝 (fun i : Fin (d+1) => p.coeff i.val)) := tendsto_pi_nhds.mpr (fun i => hx i.val)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).continuousAt.tendsto.comp h

theorem unpacked_limit {x : ℕ → ℝ[X]} (hx : ∀ n, (x n).natDegree ≤ d)
    (hp : p.natDegree ≤ d)
    (h : Tendsto (fun n => pack d (x n)) atTop (𝓝 (pack d p))) : CoeffLimit x p := by
  intro i
  by_cases hi : i ≤ d
  · exact (PiLp.continuous_apply 2 (fun _ : Fin (d+1) => ℝ)
      ⟨i,by omega⟩).continuousAt.tendsto.comp h
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (coeff_eq_zero_of_natDegree_lt ((hx n).trans_lt (by omega : d < i))).symm)

end

end StructureCompetition.ThreeShared
