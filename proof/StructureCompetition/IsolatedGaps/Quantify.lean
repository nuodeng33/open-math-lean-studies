module

public import StructureCompetition.IsolatedGaps.OldFamily

/-! Quantifying over the prefix and every actual extension state in coefficient space. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {l : Level} {n : ℕ} {p : ℝ[X]}

def After (l : Level) (n : ℕ) (p : ℝ[X]) :=
  ∃ V, Prepared l V ∧ Output V n p

theorem after_iff (l : Level) (n : ℕ) (p : ℝ[X]) :
    After l n p ↔ ∃ k : Option Side, ∃ x : Space l,
      Off (rows l) (make x.2) ∧ Output (candidate l k x) n p := by
  constructor
  · rintro ⟨V,⟨k,z,b,hb,rfl⟩,ho⟩
    have hd := hb.1
    have hh := l.degree_pos
    have hu := make_inv (n := l.degree-3) (p := b) (by omega)
    refine ⟨k,(z,coordinates (l.degree-3) b),?_⟩
    simpa only [candidate,hu] using And.intro hb.2 ho
  rintro ⟨k,x,hx,ho⟩
  exact ⟨candidate l k x,⟨k,x.1,make x.2,⟨(make_height _).trans (by omega),hx⟩,rfl⟩,ho⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ[X]}

lemma off_rows (D : Finset ℕ) (hf : Rows f) : Semi (fun x => Off D (f x)) :=
  Semi.all_finset D (p := fun i x => (f x).coeff i = 0) (fun i _ => (hf i).zero)

theorem after_semi (l : Level) (n : ℕ) (hf : Rows f) (hd : Short f) :
    Semi (fun x => After l n (f x)) := by
  simp only [after_iff]
  apply Semi.some_finite
  intro k
  have hp : Rows (fun x : E × Space l => make x.2.2) := (make_rows_snd l).pull PMap.snd
  have hv : VariableReg (fun x : E × Space l => candidate l k x.2) :=
    (var_candidate l k).pull PMap.snd
  have hh := semi_output n hv (m := l.degree) (fun x => candidate_bounded l k x.2)
    (hf.pull PMap.fst) (hd.pull Prod.fst)
  exact ((off_rows (rows l) hp).and hh).exists_vector

lemma comp_rows (hf : Rows f) (hd : Short f) (hg : Rows g) :
    Rows (fun x => (f x).comp (g x)) := by
  obtain ⟨n,hn⟩ := hd
  have he (x : E) : (f x).comp (g x) =
      ∑ i ∈ Finset.range (n+1), C ((f x).coeff i) * (g x)^i := by
    conv_lhs => rw [(f x).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn x))]
    simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp]
  simp_rw [he]
  exact Rows.sum _ (f := fun i x => C ((f x).coeff i) * (g x)^i)
    (fun i _ => (hg.pow i).scale (hf i))

end

end StructureCompetition.IsolatedGaps
