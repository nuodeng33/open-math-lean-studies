module

public import StructureCompetition.PencilSelection.SevenReduction

/-!
# Simultaneous real readouts in a 129-coordinate window

PAIR-OBSTRUCTION.md §6. Use the automatic degree bound for
seven gates. The intermediate induction records only a list of
requested coordinate vectors. A single extra product is shared
by the entire list at a successor stage.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

abbrev SevenWindow := Fin 129 → ℝ

def sevenPack (p : ℝ[X]) : SevenWindow := fun j => p.coeff j.val

def term (x : SevenWindow) (n : ℕ) := if h : n < 129 then x ⟨n,h⟩ else 0

def convolution (x y : SevenWindow) (j : Fin 129) :=
  ∑ i ∈ Finset.range (j.val+1), term x i*term y (j.val-i)

def Readable {ι : Type} (n : ℕ) (x : ι → SevenWindow) : Prop :=
  ∃ S, Program initial n S ∧ ∀ i, ∃ p ∈ S, sevenPack p = x i

abbrev Incoming (ι : Type) := Option (Option ι)

def Combines {ι : Type} (x : ι → SevenWindow) (y : Incoming ι → SevenWindow)
    (c : ι → ℝ) : Prop :=
  ∀ i j, x i j = y (some (some i)) j + c i*convolution (y none) (y (some none)) j

variable {ι : Type} {f g : ℝ[X]} {n : ℕ} {x : ι → SevenWindow}

theorem pack_convolution (p q : ℝ[X]) (j : Fin 129) :
    convolution (sevenPack p) (sevenPack q) j = (p*q).coeff j.val := by
  rw [convolution,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Finset.mem_range.mp hi
  rw [term,term,dite_eq_left (by omega : i < 129),dite_eq_left (by omega : j.val-i < 129)]
  rfl

theorem readable_zero :
    Readable 0 x ↔ ∀ i, ∀ j : Fin 129, 1 < j.val → x i j = 0 := by
  constructor
  · rintro ⟨S,hS,h⟩ i j hj
    obtain ⟨p,hp,he⟩ := h i
    rw [← he]
    exact coeff_eq_zero_of_natDegree_lt ((program_degree hS _ hp).trans_lt hj)
  intro h
  refine ⟨initial,Program.start,fun i => ⟨C (x i 0)+C (x i 1)*X,?_,?_⟩⟩
  · exact initial.add_mem (by simpa using mul_C_mem (x i 0) initial_one)
      (mul_C_mem _ initial_X)
  funext j
  rw [sevenPack,coeff_add,coeff_C,coeff_C_mul,coeff_X]
  by_cases h₁ : j = 0
  · subst j; norm_num
  by_cases h₂ : j = 1
  · subst j; norm_num
  have hj : 1 < j.val := by omega
  simp [h i j hj,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega]

theorem readable_succ :
    Readable (n+1) x ↔ ∃ y : Incoming ι → SevenWindow, ∃ c : ι → ℝ,
      Readable n y ∧ Combines x y c := by
  constructor
  · rintro ⟨S,hS,h⟩
    obtain ⟨U,hU,p,hp,q,hq,rfl⟩ := last_product hS
    have he (i : ι) : ∃ u ∈ U, ∃ c : ℝ, sevenPack (u+c • (p*q)) = x i := by
      obtain ⟨v,hv,hg⟩ := h i
      obtain ⟨u,hu,c,rfl⟩ := mem_augment.mp hv
      exact ⟨u,hu,c,hg⟩
    choose u hu c hc using he
    let a : Incoming ι → ℝ[X] := fun z => z.elim p (fun j => j.elim q u)
    refine ⟨fun j => sevenPack (a j),c,⟨U,hU,fun j => ⟨a j,?_,rfl⟩⟩,?_⟩
    · rcases j with _|(_|i)
      · exact hp
      · exact hq
      exact hu i
    intro i j
    rw [← hc i]
    change (u i+c i • (p*q)).coeff j.val = (u i).coeff j.val +
      c i*convolution (sevenPack p) (sevenPack q) j
    rw [pack_convolution,smul_eq_C_mul,coeff_add,coeff_C_mul]
  rintro ⟨y,c,⟨S,hS,h⟩,hc⟩
  obtain ⟨p,hp,he⟩ := h none
  obtain ⟨q,hq,hf⟩ := h (some none)
  refine ⟨_,hS.gate hp hq,?_⟩
  intro i
  obtain ⟨v,hv,hg⟩ := h (some (some i))
  refine ⟨v+c i • (p*q),mem_augment.mpr ⟨v,hv,c i,rfl⟩,?_⟩
  funext j
  rw [hc i j,← he,← hf,← hg,pack_convolution]
  change (v+c i • (p*q)).coeff j.val = v.coeff j.val+c i*(p*q).coeff j.val
  rw [smul_eq_C_mul,coeff_add,coeff_C_mul]

end
end StructureCompetition.PencilSelection
