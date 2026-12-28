module
public import Hist56.WordExclusions
public import Ch6Upper.CubicLineCharts

@[expose] public section

/-! Compare the continuation formulation of a program with the physical
register formulation, retaining the first nontrivial product. -/
namespace Ch6Upper.Plane56.Axis
open StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Polynomial
open MultiplicationBudget
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 21000

theorem program_iff {U : Reg} {n : ℕ} {q : ℝ[X]} :
    Computes U n q ↔ Output U n q := by
  constructor
  · intro h
    induction h with
    | finish hq => exact ⟨_,Program.start,hq⟩
    | @gate V k p f g hf hg _ ih =>
      obtain ⟨W,hw,hp⟩ := ih
      have s : Program V 1 (augment V (f*g)) := Program.gate Program.start hf hg
      rw [Nat.add_comm k 1]
      exact ⟨W,compose_program s hw,hp⟩
  · induction n generalizing U with
    | zero =>
      rintro ⟨W,h,hq⟩
      cases h
      exact .finish hq
    | succ n ih =>
      rintro ⟨W,h,hq⟩
      obtain ⟨p,hp,r,hr,ht⟩ := program_first_gate h
      exact .gate hp hr (ih ⟨_,ht,hq⟩)

theorem initial_iff {n : ℕ} {q : ℝ[X]} :
    Computes (inputs ℝ) n q ↔ Output initial n q := by
  rw [program_iff]
  have e : inputs ℝ = initial := by
    change Submodule.span ℝ ({1,X} : Set ℝ[X]) = _
    rw [Submodule.span_insert]
  rw [e]

lemma first_input {p : ℝ[X]} (h : GateInput initial p) : p = X := by
  have dh := bounded_initial _ h.mem
  have dp := h.positive
  have d : p.natDegree = 1 := by omega
  have ht : p.coeff 1 = 1 := by rw [← d]; exact h.monic.coeff_natDegree
  ext i
  rcases (by omega : i = 0 ∨ i = 1 ∨ 1 < i) with rfl|rfl|hi
  · rw [h.vanishes,coeff_X_zero]
  · rw [ht,coeff_X_one]
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
        coeff_eq_zero_of_natDegree_lt (show (X:ℝ[X]).natDegree < i by simpa using hi)]

theorem first_product {V : Reg} {l : GateWord} (h : GateHistory l V) :
    V = initial ∨ (X:ℝ[X])^2 ∈ V := by
  induction h with
  | start => exact .inl rfl
  | @push l W p q a b d _ hp hq _ _ _ _ _ ih =>
    right
    rcases ih with rfl|hx
    · rw [first_input hp,first_input hq,sq]
      exact new_mem _ _
    · exact old_mem hx

theorem square_of_output {V : Reg} {n : ℕ} {q : ℝ[X]} (h : Program initial n V)
    (hq : q ∈ V) (h56 : q.coeff 56 ≠ 0) : (X:ℝ[X])^2 ∈ V := by
  obtain ⟨_,hw,_⟩ := recorded_history h
  rcases first_product hw with rfl|hx
  · exact False.elim (h56 (coeff_eq_zero_of_natDegree_lt
      ((bounded_initial _ hq).trans_lt (by decide))))
  · exact hx

theorem physical_subst {V : Reg} {n : ℕ} (h : Program initial n V) (r a : ℝ) :
    ∃ W, Program initial n W ∧ ∀ f ∈ V, f.comp (C r * X + C a) ∈ W := by
  induction h with
  | start =>
    refine ⟨initial,Program.start,?_⟩
    intro f hf
    obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp hf
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [smul_eq_C_mul,smul_eq_C_mul,add_comp,mul_comp,mul_comp,one_comp,X_comp,C_comp,C_comp]
    exact initial.add_mem (mul_C_mem _ initial_one)
      (mul_C_mem _ (initial.add_mem (mul_C_mem _ initial_X) (constant_in initial_one _)))
  | @gate k U p q _ hp hq ih =>
    obtain ⟨W,hw,hs⟩ := ih
    refine ⟨_,hw.gate (hs _ hp) (hs _ hq),?_⟩
    intro f hf
    obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp hf
    rw [smul_eq_C_mul,add_comp,mul_comp,C_comp,mul_comp]
    exact mem_augment.mpr ⟨_,hs v hv,b,by rw [smul_eq_C_mul]⟩

#print axioms program_iff
#print axioms initial_iff
#print axioms first_product
#print axioms square_of_output
#print axioms physical_subst
end
end Ch6Upper.Plane56.Axis
