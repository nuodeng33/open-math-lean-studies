module

public import Histories.Run

/-! Degree-labelled real registers. The lower coefficients are unrestricted. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section


structure Head (V : State) (d : ℕ) (f : Poly) : Prop where
  mem : f ∈ V
  monic : f.Monic
  deg : f.natDegree=d

variable {V W : State} {a b : ℕ} {f g p : Poly} {h : History}

theorem Head.mono (hf : Head V a f) (le : V ≤ W) : Head W a f :=
  ⟨le hf.mem,hf.monic,hf.deg⟩

theorem Head.add (hf : Head V a f) (hg : Head V b g) (smaller : b < a) (c : ℝ) :
    Head V a (f+C c*g) := by
  have ht := (natDegree_C_mul_le c g).trans_lt (hg.deg.trans_lt (smaller.trans_eq hf.deg.symm))
  refine ⟨V.add_mem hf.mem ?_,hf.monic.add_of_left (degree_lt_degree ht),
    (natDegree_add_eq_left_of_natDegree_lt ht).trans hf.deg⟩
  rw [←smul_eq_C_mul]
  exact V.smul_mem c hg.mem

theorem Head.step (hf : Head V a f) (hg : Head V b g) (ord : a ≤ b)
    (rest : ∀ W, V ≤ W → Head W (a+b) (f*g) → Reaches W h p) :
    Reaches V ((a,b)::h) p := by
  have head : Head (extend V (f*g)) (a+b) (f*g) :=
    ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),hf.monic.mul hg.monic,
     by rw [natDegree_mul hf.monic.ne_zero hg.monic.ne_zero,hf.deg,hg.deg]⟩
  obtain ⟨W,tail,hp⟩ := rest _ le_sup_left head
  exact ⟨W,walk_cons_iff.mpr ⟨f,hf.mem,g,hg.mem,hf.deg,hg.deg,ord,tail⟩,hp⟩

theorem head_input : Head (inputs ℝ) 1 X :=
  ⟨Submodule.subset_span (by simp),monic_X,natDegree_X⟩

theorem read (c : Fin 35 → ℝ) (h₀ : (1 : Poly) ∈ V) (hx : X ∈ V)
    {A B D E F G : Poly} (ha : A ∈ V) (hb : B ∈ V) (hd : D ∈ V)
    (he : E ∈ V) (hf : F ∈ V) (hg : G ∈ V) :
    Reaches V [] (C (c 27)+C (c 28)*X+C (c 29)*A+C (c 30)*B+C (c 31)*D+
      C (c 32)*E+C (c 33)*F+C (c 34)*G) := by
  have scale (r : ℝ) {x : Poly} (mem : x ∈ V) : C r*x ∈ V := by
    rw [←smul_eq_C_mul]; exact V.smul_mem _ mem
  have cst : C (c 27) ∈ V := by simpa using scale (c 27) h₀
  exact ⟨V,.nil _,by repeat' first | assumption | apply V.add_mem | apply scale⟩

end
end MultiplicationBudget.Histories
