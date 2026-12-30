import KSFinalYFixed

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {X : Type*} [Ring X] [Algebra ℚ X] (A : Subalgebra ℚ X)

/-- Background operations plus any finite sequence of charged operators. -/
def circuits (W : Set X) := Algebra.adjoin ℚ ((A : Set X) ∪ W)

/-- A single use of a single member of the charged set. -/
def single (W : Set X) (P : X) : Prop :=
  ∃ M∈W, ∃ T∈A, ∃ U∈A, ∃ V∈A, P=T+U*M*V

theorem background_le (W : Set X) : A ≤ circuits A W :=
  fun _ h => Algebra.subset_adjoin (Or.inl h)

theorem single_mem (W : Set X) {P : X} (h : single A W P) : P∈circuits A W := by
  rcases h with ⟨M,hM,T,hT,U,hU,V,hV,rfl⟩
  let B := circuits A W
  have hm : M∈B := Algebra.subset_adjoin (Or.inr hM)
  have ha : A ≤ B := background_le A W
  exact B.add_mem (ha hT) (B.mul_mem (B.mul_mem (ha hU) hm) (ha hV))

/-- The two-sided span of a designated element with background coefficients. -/
def sandwich (R : X) : Submodule ℚ X := Submodule.span ℚ
  {M | ∃ U∈A, ∃ V∈A, M=U*R*V}

theorem middle (R : X) : R ∈ sandwich A R :=
  Submodule.subset_span ⟨1,A.one_mem,1,A.one_mem,by rw [one_mul,mul_one]⟩

theorem carry (R : X) {U V M : X} (hu : U∈A) (hv : V∈A) (hm : M∈sandwich A R) :
    U*M*V ∈ sandwich A R := by
  induction hm using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hT
    exact Submodule.subset_span ⟨U*a,A.mul_mem hu ha,b*V,A.mul_mem hb hv,by simp only [mul_assoc]⟩
  | zero => rw [mul_zero,zero_mul];exact (sandwich A R).zero_mem
  | add T S _ _ hT hS =>
    rw [mul_add,add_mul]
    exact (sandwich A R).add_mem hT hS
  | smul c T _ hT =>
    rw [mul_smul_comm,smul_mul_assoc]
    exact (sandwich A R).smul_mem c hT

theorem expand (R M : X) (h : ∀ a∈A, ∀ b∈A, R*(a*M*b)*R ∈ A)
    {U V : X} (hu : U∈sandwich A R) (hv : V∈sandwich A R) : U*M*V∈A := by
  induction hu using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hT
    induction hv using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨c,hc,d,hd,rfl⟩ := hS
      have hh := A.mul_mem (A.mul_mem ha (h b hb c hc)) hd
      simpa only [mul_assoc] using hh
    | zero => rw [mul_zero];exact A.zero_mem
    | add T S _ _ hT hS => rw [mul_add];exact A.add_mem hT hS
    | smul c T _ hT => rw [mul_smul_comm];exact A.smul_mem hT c
  | zero => rw [zero_mul,zero_mul];exact A.zero_mem
  | add T S _ _ hT hS => rw [add_mul,add_mul];exact A.add_mem hT hS
  | smul c T _ hT => rw [smul_mul_assoc,smul_mul_assoc];exact A.smul_mem hT c

end Signal
end
end KSFinal
