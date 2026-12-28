module

public import MatrixCertificates.MultiplicationHighStrip
public import MatrixCertificates.MultiplicationNormalizedFactors
public import MatrixCertificates.MultiplicationSymbolicCharts

@[expose] public section

/-! A five-parameter cover of an octic prefix and a second, redundant-height
product. After subtracting old registers, both octics share the same highest
part. The remainders live in the three missing degrees 3,5,6. -/
namespace MultiplicationBudget.DualEight
open Polynomial MultiplicationBudget.Normal HighStrip
noncomputable section

def gapDeg : Fin 3 → ℕ := ![3,5,6]
def m {A : Type*} [CommRing A] (j : Fin 3) : A[X] := X^(gapDeg j)
def combo (a : Fin 3 → ℝ) : ℝ[X] := ∑ j, a j • m j
def base (c : ℝ) : List ℝ[X] := [G c, X^2, X]

def frame {A : Type*} [CommRing A] (j : Fin 3) (p : Fin 5 → A) : List A[X] :=
  let M₁ := m (j.succAbove 0)
  let M₂ := m (j.succAbove 1)
  [(G (p 0))^2 + C (p 3)*M₁ + C (p 4)*M₂,
   m j + C (p 1)*M₁ + C (p 2)*M₂, G (p 0), X^2, X]

def basis (j : Fin 3) : Symbolic.Basis (Fin 5) := frame j MvPolynomial.X
theorem basis_length (j : Fin 3) : (basis j).length = 5 := rfl
theorem specialize (j : Fin 3) (p : Fin 5 → ℝ) :
    Symbolic.spec p (basis j) = frame j p := by
  simp [Symbolic.spec, basis, frame, G, m]

private theorem extend {b : ℝ[X]} {bs : List ℝ[X]} {W : Space ℝ}
    (hb : b ∈ W) (hl : spanList bs ≤ W) : spanList (b::bs) ≤ W := by
  exact sup_le hl (Submodule.span_le.mpr (by simpa using hb))

private theorem planes (c : ℝ) (h r : Fin 3 → ℝ) :
    ∃ (j : Fin 3) (p : Fin 5 → ℝ), spanList (base c) ≤ spanList (frame j p) ∧
      (G c)^2 + combo h ∈ spanList (frame j p) ∧ combo r ∈ spanList (frame j p) := by
  have choosePivot : ∃ j, r j ≠ 0 ∨ ∀ i, r i=0 := by
    by_cases hv : ∃ j, r j ≠ 0
    · obtain ⟨j,hj⟩ := hv; exact ⟨j,Or.inl hj⟩
    · exact ⟨0,Or.inr (by simpa using hv)⟩
  obtain ⟨j,hj⟩ := choosePivot
  let k (i : Fin 2) := r (j.succAbove i)/r j
  have repr (i : Fin 2) : r (j.succAbove i) = r j * k i := by
    rcases hj with ne|zero
    · dsimp [k]; field_simp
    · simp [k,zero]
  let t (i : Fin 2) := h (j.succAbove i) - h j * k i
  let p : Fin 5 → ℝ := ![c,k 0,k 1,t 0,t 1]
  let v : ℝ[X] := m j + C (k 0)*m (j.succAbove 0) + C (k 1)*m (j.succAbove 1)
  let w : ℝ[X] := (G c)^2 + C (t 0)*m (j.succAbove 0) + C (t 1)*m (j.succAbove 1)
  have he : frame j p = w::v::base c := rfl
  have hv : v∈spanList (frame j p) := he ▸ tail_le w _ (head_mem v _)
  have hw : w∈spanList (frame j p) := he ▸ head_mem w _
  have rr : combo r = r j • v := by
    rw [combo, Fin.sum_univ_succAbove _ j, Fin.sum_univ_two, repr 0, repr 1]
    simp only [v, smul_eq_C_mul, map_mul]
    ring
  have hh : (G c)^2 + combo h = w + h j • v := by
    rw [combo, Fin.sum_univ_succAbove _ j, Fin.sum_univ_two]
    simp only [w, v, t, smul_eq_C_mul, map_sub, map_mul]
    ring
  exact ⟨j,p,he ▸ (tail_le v _).trans (tail_le w _),
    hh ▸ Submodule.add_mem _ hw (Submodule.smul_mem _ _ hv),
    rr ▸ Submodule.smul_mem _ _ hv⟩

private theorem base_low : spanList ([X^2,X] : List ℝ[X]) ≤ Polynomial.degreeLE ℝ 2 := by
  apply extend (by simp [Polynomial.mem_degreeLE])
  apply extend (by simp [Polynomial.mem_degreeLE])
  exact Submodule.span_le.mpr (by simp [Polynomial.mem_degreeLE])

private theorem split_base (c : ℝ) {p : ℝ[X]} (hp : p ∈ spanList (base c)) :
    ∃ a : ℝ, ∃ f : ℝ[X], f.natDegree ≤ 2 ∧ p = f + a • G c := by
  obtain ⟨f,hf,g,hg,eq⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hg
  exact ⟨a,f,natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp (base_low hf)),eq.symm⟩

private theorem decompose_six (c : ℝ) (p : ℝ[X]) (hp : p.natDegree ≤ 6) :
    ∃ e ∈ spanList (base c), ∃ r : Fin 3 → ℝ, p = e + combo r := by
  let e : ℝ[X] := C (p.coeff 0) + p.coeff 1 • X + p.coeff 2 • X^2 + p.coeff 4 • G c
  have he : e ∈ spanList (base c) := by
    have x1 : (X : ℝ[X]) ∈ spanList (base c) :=
      tail_le _ _ (tail_le _ _ (head_mem _ _))
    have x2 : (X^2 : ℝ[X]) ∈ spanList (base c) := tail_le _ _ (head_mem _ _)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (c_mem ..)
      (Submodule.smul_mem _ _ x1)) (Submodule.smul_mem _ _ x2)) (Submodule.smul_mem _ _ (head_mem _ _))
  refine ⟨e,he,![p.coeff 3-c*p.coeff 4,p.coeff 5,p.coeff 6],?_⟩
  calc p = ∑ i ∈ Finset.range 7, C (p.coeff i)*X^i :=
          p.as_sum_range_C_mul_X_pow' (by omega)
       _ = _ := by
          norm_num [e,combo,Fin.sum_univ_three,m,gapDeg,G,Finset.sum_range_succ,smul_eq_C_mul]
          ring_nf

theorem cover_repr (c u v w : ℝ) (f : ℝ[X]) (e : ℝ[X]) (he : e∈spanList (base c))
    (d : ℝ) (b : Fin 3 → ℝ) (hf : f = e + d • (G c)^2 + combo b) :
    ∃ (j : Fin 3) (p : Fin 5 → ℝ),
      spanList (f :: H c u v w :: base c) ≤ spanList (Symbolic.spec p (basis j)) := by
  let h : Fin 3 → ℝ := ![w,v,u]
  let r : Fin 3 → ℝ := fun i => b i-d*h i
  obtain ⟨j,p,hb,hh,hr⟩ := planes c h r
  have hm : H c u v w = (G c)^2+combo h := by
    simp [H, combo, h, Fin.sum_univ_three, m, gapDeg, smul_eq_C_mul]
    ring
  rw [← hm] at hh
  have ff : f = e + d • H c u v w + combo r := by
    rw [hf,hm]
    simp [combo,r,Fin.sum_univ_three,smul_eq_C_mul,map_sub,map_mul]
    ring
  refine ⟨j,p,?_⟩
  rw [specialize]
  apply extend _ (extend hh hb)
  exact ff ▸ Submodule.add_mem _ (Submodule.add_mem _ (hb he) (Submodule.smul_mem _ d hh)) hr

/-- The extra product is made from the pre-octic quartic span. Nonconstant
factors involving the degree-eight pivot would instead increase the maximum. -/
theorem cover (c u v w : ℝ) {f g : ℝ[X]}
    (hf : f ∈ spanList (base c)) (hg : g ∈ spanList (base c)) :
    ∃ (j : Fin 3) (p : Fin 5 → ℝ),
      spanList (f*g :: H c u v w :: base c) ≤ spanList (Symbolic.spec p (basis j)) := by
  obtain ⟨a,y,hy,ef⟩ := split_base c hf
  obtain ⟨b,z,hz,eg⟩ := split_base c hg
  let s : ℝ[X] := y*z + (a • G c)*z + (b • G c)*y
  have g4 : (G c).natDegree ≤ 4 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · simp
    · apply (natDegree_mul_le ..).trans
      simp
  have dh : s.natDegree ≤ 6 := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · apply (natDegree_add_le ..).trans
      apply max_le
      · exact (natDegree_mul_le ..).trans (by omega)
      · exact (natDegree_mul_le ..).trans (by have := (natDegree_smul_le a (G c)).trans g4; omega)
    · exact (natDegree_mul_le ..).trans (by have := (natDegree_smul_le b (G c)).trans g4; omega)
  obtain ⟨e,he,r,er⟩ := decompose_six c s dh
  apply cover_repr c u v w _ e he (a*b) r
  calc f*g = s + (a*b) • (G c)^2 := by rw [ef,eg]; simp only [s,smul_eq_C_mul,map_mul]; ring
       _ = _ := by rw [er]; abel

theorem redundant (c u v w : ℝ) {f : ℝ[X]} (hf : f ∈ spanList (H c u v w :: base c)) :
    ∃ (j : Fin 3) (p : Fin 5 → ℝ),
      spanList (f :: H c u v w :: base c) ≤ spanList (Symbolic.spec p (basis j)) := by
  obtain ⟨j,p,inc⟩ := cover c u v w (f:=0) (g:=0)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
  have old := (tail_le (0*0 : ℝ[X]) (H c u v w :: base c)).trans inc
  exact ⟨j,p,extend (old hf) old⟩

#print axioms cover

end
end MultiplicationBudget.DualEight
