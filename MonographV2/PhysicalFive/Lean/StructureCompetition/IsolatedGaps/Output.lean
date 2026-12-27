module

public import StructureCompetition.IsolatedGaps.Variable

/-! Semialgebraicity of actual readout after any number of unrestricted extensions. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

def Output (V : Reg) (n : ℕ) (p : ℝ[X]) :=
  ∃ W, Program V n W ∧ p ∈ W

lemma program_first_gate {V W : Reg} {n : ℕ} (h : Program V (n+1) W) :
    ∃ p ∈ V, ∃ q ∈ V, Program (augment V (p*q)) n W := by
  induction n generalizing W with
  | zero =>
    obtain ⟨p,hp,q,hq,rfl⟩ := last_one h
    exact ⟨p,hp,q,hq,.start⟩
  | succ n ih =>
    cases h with
    | gate hs hf hg =>
      obtain ⟨p,hp,q,hq,h⟩ := ih hs
      exact ⟨p,hp,q,hq,h.gate hf hg⟩

abbrev Inputs (m : ℕ) := (Fin (m+1) → ℝ) × (Fin (m+1) → ℝ)

lemma output_succ {V : Reg} {m : ℕ} (hb : bounded V m) (n : ℕ) (p : ℝ[X]) :
    Output V (n+1) p ↔ ∃ y : Inputs m, make y.1 ∈ V ∧ make y.2 ∈ V ∧
      Output (augment V (make y.1*make y.2)) n p := by
  constructor
  · rintro ⟨W,hw,hp⟩
    obtain ⟨a,ha,b,hb',h⟩ := program_first_gate hw
    refine ⟨(coordinates (m+1) a,coordinates (m+1) b),?_⟩
    simp only [make_inv (Nat.lt_succ_of_le (hb a ha)),make_inv (Nat.lt_succ_of_le (hb b hb'))]
    exact ⟨ha,hb',W,h,hp⟩
  rintro ⟨y,ha,hb',W,hw,hp⟩
  refine ⟨W,?_,hp⟩
  rw [Nat.add_comm]
  exact compose_program (Program.start.gate ha hb') hw

lemma make_short {n : ℕ} : Short (make (n := n)) := ⟨_,make_height⟩

theorem semi_output (n : ℕ) {E : Type} [AddCommGroup E] [Module ℝ E]
    {V : E → Reg} {p : E → ℝ[X]} {m : ℕ} (hv : VariableReg V) (hb : ∀ x, bounded (V x) m)
    (hp : Rows p) (hd : Short p) : Semi (fun x => Output (V x) n (p x)) := by
  induction n generalizing E m with
  | zero =>
    refine (hv.test PMap.id hp hd).congr ?_
    intro x
    constructor
    · exact fun h => ⟨_,.start,h⟩
    rintro ⟨W,hw,hm⟩
    cases hw
    exact hm
  | succ n ih =>
    let T := E × Inputs m
    let a (x : T) := make x.2.1
    let b (x : T) := make x.2.2
    have ha : Rows a := make_rows.pull (PMap.fst.comp PMap.snd)
    have hc : Rows b := make_rows.pull (PMap.snd.comp PMap.snd)
    have hu : Short a := make_short.pull (fun x : T => x.2.1)
    have hw : Short b := make_short.pull (fun x : T => x.2.2)
    have hv' : VariableReg (fun x : T => V x.1) := hv.pull PMap.fst
    have he : VariableReg (fun x : T => augment (V x.1) (a x*b x)) :=
      VariableReg.extend (E := T) (V := fun x => V x.1) (p := fun x => a x*b x)
        hv' (ha.mul hc) (hu.mul hw)
    have ht (x : T) : bounded (augment (V x.1) (a x*b x)) (m+m) := by
      refine bounded_augment (bounded_mono (hb _) (by omega)) (natDegree_mul_le.trans ?_)
      exact Nat.add_le_add (make_height _) (make_height _)
    have hn := ih (E := T) (m := m+m) (V := fun x => augment (V x.1) (a x*b x))
      (p := fun x => p x.1) he ht (hp.pull PMap.fst) (hd.pull Prod.fst)
    have hh := (hv.test PMap.fst ha hu).and ((hv.test PMap.fst hc hw).and hn)
    exact hh.exists_vector.congr fun x => (output_succ (hb x) n (p x)).symm

end

end StructureCompetition.IsolatedGaps
