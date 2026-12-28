import OrbitHigh
import DropUnion.SemiDimensionCore
import DropUnion.PolyRowsCore

/-! Section 10.5.2. The coefficient functional at zero is reserved for the
constant vector. Only n - 1 more coordinate functionals are required,
chosen from a finite collection independent of the old space. -/
namespace MF25.FullOrbit.FamilyBound
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open MultiplicationBudget.DropUnion StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1000000

variable {h n : ℕ} {V : Reg}

theorem recover {p : ℝ[X]} (d : p.natDegree ≤ h) :
    polynomial (vector h p) = p := by
  exact (Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i)*X^i) (h+1)).trans
    (p.as_sum_range_C_mul_X_pow' (by omega)).symm

theorem finite_old (hd : bounded V h) : FiniteDimensional ℝ V := by
  let L : V →ₗ[ℝ] VectorAt h :=
    LinearMap.pi (fun i : Fin (h+1) => (lcoeff ℝ i.val).comp V.subtype)
  apply FiniteDimensional.of_injective L
  intro p q hq
  apply Subtype.ext
  change vector h p.val = vector h q.val at hq
  exact (recover (hd _ p.property)).symm.trans
    ((congrArg polynomial hq).trans (recover (hd _ q.property)))

def off (V : Reg) (i : ℕ) : Reg := V ⊓ LinearMap.ker (lcoeff ℝ i)

lemma off_lt {p : ℝ[X]} {i : ℕ} (hp : p ∈ V) (nz : p.coeff i ≠ 0) : off V i < V := by
  refine lt_iff_le_not_ge.mpr ⟨inf_le_left,?_⟩
  exact fun le => nz (LinearMap.mem_ker.mp (le hp).2)

theorem sample_coords (hd : bounded V h) (hn : Module.finrank ℝ V ≤ n) :
    ∃ a : Fin n → Fin (h+1), ∀ p ∈ V, (∀ i, p.coeff (a i).val = 0) → p = 0 := by
  induction n generalizing V with
  | zero =>
    let := finite_old hd
    have he : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    exact ⟨Fin.elim0,fun p hp _ => by simpa [he] using hp⟩
  | succ n ih =>
    by_cases all : ∀ p ∈ V, p = 0
    · exact ⟨fun _ => 0,fun p hp _ => all p hp⟩
    push Not at all
    obtain ⟨p,hp,nz⟩ := all
    let j : Fin (h+1) := ⟨p.natDegree,Nat.lt_succ_of_le (hd p hp)⟩
    let := finite_old hd
    have lt := off_lt (i:=j.val) hp (coeff_natDegree.trans_ne (leadingCoeff_ne_zero.mpr nz))
    have small := Submodule.finrank_lt_finrank_of_lt lt
    have bd : bounded (off V j.val) h := fun q hq => hd q hq.1
    obtain ⟨a,ha⟩ := ih bd (by omega)
    refine ⟨Fin.cons j a,fun q hq hz => ha q ⟨hq,?_⟩ ?_⟩
    · exact LinearMap.mem_ker.mpr (show q.coeff j.val=0 by simpa using hz 0)
    intro i
    simpa using hz i.succ

abbrev Labels (h d : ℕ) := Fin d → Fin (h+1)

def sample {d : ℕ} (a : Labels h d) (x : VectorAt h) : Model d := fun i => x (a i)

def separates {d : ℕ} (V : Reg) (a : Labels h d) : Prop :=
  ∀ p q : ℝ[X], p ∈ V → q ∈ V → p.coeff 0 = q.coeff 0 →
    sample a (vector h p) = sample a (vector h q) → p=q

theorem reserve (hd : bounded V h) (one : (1 : ℝ[X]) ∈ V)
    (hn : Module.finrank ℝ V ≤ n) :
    0 < n ∧ ∃ a : Labels h (n-1), separates V a := by
  let := finite_old hd
  have lt := Submodule.finrank_lt_finrank_of_lt (off_lt (i:=0) one (by simp))
  have bd : bounded (off V 0) h := fun p hp => hd p hp.1
  obtain ⟨a,ha⟩ := sample_coords (n:=n-1) bd (by omega)
  refine ⟨by omega,a,?_⟩
  intro p q hp hq h0 he
  apply sub_eq_zero.mp
  refine ha (p-q) ⟨V.sub_mem hp hq,LinearMap.mem_ker.mpr ?_⟩ ?_
  · rw [lcoeff_apply,coeff_sub,h0,sub_self]
  intro i
  rw [coeff_sub,sub_eq_zero]
  exact congrFun he i

#print axioms finite_old
#print axioms reserve
end
end MF25.FullOrbit.FamilyBound
