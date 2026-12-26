module

public import BCScalar.Candidate

/-! PAIR-CHARTS. Lifting finite pair limits while retaining all six old coefficients in the scalar comparison. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

abbrev Domain (s : Kind) := Coeff s.m × Coeff s.n

def assemble (s : Kind) (u : Auxiliary) (v : Domain s) :=
  terminal s (fromVec s.m v.1) (fromVec s.n v.2) u

lemma assembled (mg : Head s.m G) (md : Head s.n D) (u : Auxiliary) :
    assemble s u (vec s.m G,vec s.n D) = terminal s G D u := by
  simp only [assemble,fromVec_vec mg.degree.le,fromVec_vec md.degree.le]

lemma cont_assemble (s : Kind) (u : Auxiliary) : ContRows (assemble s u) := by
  have hg : ContRows (fun v : Domain s => fromVec s.m v.1) := (cont_read _).comp continuous_fst
  have hd : ContRows (fun v : Domain s => fromVec s.n v.2) := (cont_read _).comp continuous_snd
  exact (hg.mul hd).add (cont_writeAux (s.cont_prefix hg hd) continuous_const)

lemma cap_assemble (s : Kind) (u : Auxiliary) (v : Domain s) :
    (assemble s u v).natDegree ≤ 32 := by
  have hs := s.sixth
  have hm := fromVec_cap s.m v.1
  have hn := fromVec_cap s.n v.2
  have hp : (fromVec s.m v.1 * fromVec s.n v.2).natDegree ≤ 32 :=
    natDegree_mul_le.trans ((Nat.add_le_add hm hn).trans_eq hs)
  exact (natDegree_add_le ..).trans (max_le hp
    ((cap_V _ _ (old_mem _ _)).trans (by decide)))

theorem Candidate.limit (x : Candidate s) (u : Auxiliary)
    (F : ℝ[X] → Coefficients) {S : Set Coefficients}
    (hc : Continuous (fun v => F (assemble s u v)))
    (h : ∀ P, Path s P → Head 32 P → F P ∈ S) :
    F (x.value u) ∈ closure S := by
  have hs : (fun v => F (assemble s u v)) '' normalized s.m s.n s.relation ⊆ S := by
    rintro _ ⟨_,⟨G,D,mg,md,hr,rfl⟩,rfl⟩
    simp only [assembled mg md]
    have ht := true_terminal hr mg md u
    exact h _ ht.1 ht.2
  have hb := s.bounds
  have hv := normalized_mem s.supports (by omega) (by omega) x.mg x.md x.hj
  have hh := closure_mono hs (image_closure_subset_closure_image hc (mem_image_of_mem _ hv))
  rwa [assembled x.mg x.md] at hh

theorem Candidate.centered_limit (x : Candidate s) (u : Auxiliary) :
    coeffs (x.value u) ∈ closure (raw s) :=
  x.limit u coeffs (encode.continuous.comp ((cont_assemble s u).vec 32))
    (fun P hp hm => ⟨P,hp,hm,rfl⟩)

theorem Candidate.affine_limit (x : Candidate s) (u : Auxiliary) (ha : a ≠ 0) (t : ℝ) :
    coeffs (act a t (x.value u)) ∈ closure (outputs s) := by
  have hc := (cont_assemble s u).translate (cap_assemble s u)
    (show Continuous (fun _ : Domain s => t) from continuous_const)
  exact x.limit u (fun P => coeffs (act a t P))
    (encode.continuous.comp ((hc.smul continuous_const).vec 32))
    (fun P hp _ => ⟨_,hp.affine ha t,rfl⟩)

theorem centered_closure (s : Kind) : closure (centeredSet s) = closure (raw s) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono (raw_subset s))
  rintro _ ⟨x,u,rfl⟩
  exact x.centered_limit u

theorem full_closure (s : Kind) : closure (fullSet s) = closure (outputs s) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono (outputs_subset s))
  rintro _ ⟨x,u,a,t,ha,rfl⟩
  exact x.affine_limit u ha t

end
end MultiplicationBudget.BCScalar
