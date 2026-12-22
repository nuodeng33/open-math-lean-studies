module

public import StructureCompetition.PencilSelection.RepeatedDrop

/-!
# The common third and seventh rows in the two special prefixes

SEVEN-FLAG.md §1. At a fourth-degree pivot with no third row,
all quartics share a slope. A product at the doubled peak then
determines the seventh row of every octic in the register space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def fourPivots : Finset ℕ := {0,1,2,4}
def eightPivots : Finset ℕ := {0,1,2,4,8,16}
def quarticSlope (e : ℕ → ℝ[X]) := (e 4).coeff 3

variable {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {p : ℝ[X]} {n : ℕ}

theorem GateRows.lower_at (h : GateRows V D e) (hn : n ∈ D)
    (hp : p ∈ V) (hd : p.natDegree ≤ n) :
    (p-C (p.coeff n)*e n).natDegree ≤ previous D n := by
  let q := p-C (p.coeff n)*e n
  have hm : q ∈ V := V.sub_mem hp (mul_C_mem _ (h.stored _ hn))
  have hh : q.natDegree ≤ n :=
    (natDegree_sub_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans (h.bound _ hn)))
  have hu : q.coeff n = 0 := by
    rw [show q = p-C (p.coeff n)*e n from rfl,coeff_sub,coeff_C_mul,h.top hn,mul_one,sub_self]
  by_cases hq : q = 0
  · change q.natDegree ≤ _
    simp [hq]
  have ht := hh.lt_of_ne (fun he =>
    (leadingCoeff_ne_zero.mpr hq) (by rw [← coeff_natDegree,he];exact hu))
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨h.shape _ hm hq,ht⟩)

theorem GateRows.align4 (h : GateRows V D e) (hn : 4 ∈ D) (hz : previous D 4 = 2)
    (hp : p ∈ V) (hd : p.natDegree ≤ 4) : p ∈ alignedRows 1 (quarticSlope e) := by
  have hh := h.lower_at hn hp hd
  rw [hz] at hh
  have he := coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide : 2 < 3))
  rw [coeff_sub,coeff_C_mul,sub_eq_zero] at he
  refine aligned_iff.mpr ⟨hd,?_⟩
  change p.coeff 3 = ((1:ℕ):ℝ)*quarticSlope e*p.coeff 4
  rw [he,quarticSlope,Nat.cast_one,one_mul,mul_comm]

theorem GateRows.small_align (h : GateRows V eightPivots e) (hp : p ∈ V)
    (hd : p.natDegree ≤ 4) : p ∈ alignedRows 1 (quarticSlope e) :=
  h.align4 (by decide) (by decide) hp hd

theorem GateRows.octic_align (h : GateRows V eightPivots e) (hv : Program initial n V) :
    e 8 ∈ alignedRows 2 (quarticSlope e) := by
  obtain ⟨U,k,hk,hi,hb,p,hp,_,_,_,_,hd,_,_⟩ :=
    h.peak hv (a := 8) (by decide) (by decide)
  have hl : TwoLevels U 4 := by
    intro u hu
    by_cases hn : u = 0
    · simp [hn]
    have hx := h.shape u (hi hu) hn
    have hy := hb u hu
    simp only [eightPivots,Finset.mem_insert,Finset.mem_singleton] at hx
    omega
  obtain ⟨_,_,_,hm,_,a,ha,b,hb',ha',hb'',h₁,h₂,he⟩ :=
    peak_witness hk (by decide : 0 < 4) hl (fun he => by have := he p hp; omega)
  have hu := aligned_mul (i := 1) (j := 1) (by decide) (by decide)
    (h.small_align (hi (hm ha)) h₁.le) (h.small_align (hi (hm hb')) h₂.le)
  have hs : SameRow V 8 (a*b) :=
    ⟨hi he,ha'.mul hb'',by rw [ha'.natDegree_mul hb'',h₁,h₂]⟩
  have hm' := (h.column (by decide : 8 ∈ eightPivots)).difference hs h
  rw [show previous eightPivots 8 = 4 by decide] at hm'
  have hc : e 8-a*b ∈ alignedRows 2 (quarticSlope e) :=
    aligned_lower (V := belowRow 4) (k := 2) (fun _ hm => below_iff.mp hm)
      (by decide) (below_iff.mpr hm')
  simpa only [sub_add_cancel] using (alignedRows 2 (quarticSlope e)).add_mem hc hu

theorem GateRows.align8 (h : GateRows V eightPivots e) (hv : Program initial n V)
    (hp : p ∈ V) (hd : p.natDegree ≤ 8) : p ∈ alignedRows 2 (quarticSlope e) := by
  have he := h.lower_at (by decide : 8 ∈ eightPivots) hp hd
  rw [show previous eightPivots 8 = 4 by decide] at he
  have hh := h.small_align (V.sub_mem hp (mul_C_mem _ (h.stored _ (by decide)))) he
  have hu := (alignedRows 2 (quarticSlope e)).add_mem (aligned_mono (by decide : 1 < 2) hh)
    (mul_C_mem (p.coeff 8) (h.octic_align hv))
  rwa [sub_add_cancel] at hu

end
end StructureCompetition.PencilSelection
