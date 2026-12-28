module

public import StructureCompetition.IsolatedGaps.Margins

/-! A genuine Euclidean chart for all monic centered polynomials of prescribed third drop. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

def make {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∑ i : Fin n, C (x i) * X^(i:ℕ)

def coordinates (n : ℕ) (p : ℝ[X]) (i : Fin n) := p.coeff i

lemma make_get {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : (make x).coeff j = x j := by
  simp only [make,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]
  simp

lemma make_high {n j : ℕ} (x : Fin n → ℝ) (hj : n ≤ j) : (make x).coeff j = 0 := by
  rw [make,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_X_pow,ne_of_gt (i.isLt.trans_le hj)]

lemma make_height {n : ℕ} (x : Fin n → ℝ) : (make x).natDegree ≤ n-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun _ h => make_high x (by omega)

lemma make_inv {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) :
    make (coordinates n p) = p := by
  ext j
  by_cases hj : j < n
  · exact make_get _ ⟨j,hj⟩
  rw [make_high _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]

lemma make_rows {n : ℕ} : Rows (make (n := n)) :=
  Rows.sum _ (f := fun i (x : Fin n → ℝ) => C (x i) * X^(i:ℕ))
    (fun i _ => (Rows.fixed _).scale (PMap.proj i).scalar)

abbrev Space (l : Level) := ℝ × (Fin (l.degree-3) → ℝ)

def encode (l : Level) (β : ℝ) (x : Space l) := header l x.1 β + make x.2
def decode (l : Level) (Y : ℝ[X]) : Space l :=
  (Y.coeff (l.degree-2),coordinates (l.degree-3) (tail l Y (Y.coeff (l.degree-2))
    (Y.coeff (l.degree-3))))
def fifth (l : Level) (x : Space l) := (make x.2).coeff (l.degree-5)

variable {l : Level} {Y : ℝ[X]} {z β g : ℝ}

lemma encode_head (l : Level) (β : ℝ) (x : Space l) :
    Head l (encode l β x) x.1 β (fifth l x) :=
  head_add l _ _ ((make_height x.2).trans (by omega))

theorem decode_encode (l : Level) (β : ℝ) (x : Space l) : decode l (encode l β x) = x := by
  have hh := encode_head l β x
  rw [decode,hh.2.1,hh.2.2.1,tail,encode,add_sub_cancel_left]
  exact Prod.ext rfl (funext (make_get x.2))

theorem Head.encode_decode (hy : Head l Y z β g) : encode l β (decode l Y) = Y := by
  have h := l.degree_pos
  have ht : (tail l Y z β).natDegree < l.degree-3 := by have := hy.tail_degree;omega
  rw [encode,decode,hy.2.1,hy.2.2.1]
  change header l z β + make (coordinates (l.degree-3) (tail l Y z β)) = Y
  rw [make_inv ht,tail,add_sub_cancel]

lemma make_rows_snd (l : Level) : Rows (fun x : Space l => make x.2) :=
  fun j => (make_rows j).comp PMap.snd

lemma encode_rows (l : Level) (β : ℝ) : Rows (encode l β) :=
  (Rows.head l PMap.fst.scalar (.const β)).add (make_rows_snd l)

lemma fifth_poly (l : Level) : IsPoly (fifth l) := make_rows_snd l _

end

end StructureCompetition.IsolatedGaps
