import GaussCubeCharts
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Hom.Basic

/-! A finite sign construction and the rational discriminant calculation. -/
namespace GaussCube

section Signs
variable {M N S I : Type*} [CommGroup M] [CommGroup N] [CommGroup S]
variable (norm : M →* N) (sgn : M →* S) (lifts : I → M)

theorem flip_pair (eq : ∀ i j, norm (lifts i) = norm (lifts j))
    (inv : ∀ i, (sgn (lifts i))⁻¹ = sgn (lifts i)) (i j : I) :
    norm (lifts i / lifts j) = 1 ∧
      sgn (lifts i / lifts j) = sgn (lifts i) * sgn (lifts j) := by
  constructor
  · rw [map_div, eq i j, div_self']
  · rw [map_div, div_eq_mul_inv, inv]

def paired (v : List I) : M :=
  match v with
  | [] => 1
  | [_] => 1
  | i :: j :: rest => (lifts i / lifts j) * paired rest

theorem flip_even (eq : ∀ i j, norm (lifts i) = norm (lifts j))
    (inv : ∀ i, (sgn (lifts i))⁻¹ = sgn (lifts i)) (v : List I)
    (he : v.length % 2 = 0) :
    norm (paired lifts v) = 1 ∧
      sgn (paired lifts v) = (v.map (fun i => sgn (lifts i))).prod := by
  match v with
  | [] => simp [paired]
  | [_] => simp at he
  | i :: j :: rest =>
    have hr : rest.length % 2 = 0 := by
      simp only [List.length_cons] at he
      omega
    obtain ⟨hn, hs⟩ := flip_pair norm sgn lifts eq inv i j
    obtain ⟨hn', hs'⟩ := flip_even eq inv rest hr
    simp only [paired, map_mul, hn, hs, hn', hs', one_mul,
      List.map_cons, List.prod_cons, mul_assoc, and_self]
termination_by v.length

theorem correct_sign (eq : ∀ i j, norm (lifts i) = norm (lifts j))
    (inv : ∀ i, (sgn (lifts i))⁻¹ = sgn (lifts i)) (v : List I)
    (he : v.length % 2 = 0) (a : M)
    (ha : sgn a = (v.map (fun i => sgn (lifts i))).prod) :
    ∃ b, norm b = norm a ∧ sgn b = 1 := by
  obtain ⟨hn, hs⟩ := flip_even norm sgn lifts eq inv v he
  exact ⟨a / paired lifts v, by rw [map_div, hn, div_one],
    by rw [map_div, hs, ← ha, div_self']⟩
end Signs

section Det
variable {F : Type*} [Field F]

/-- Even repetition cannot change a square class. -/
theorem even_change (q a : F) (k : ℕ) :
    q * a^(2*k) = q * (a^k)^2 := by
  rw [Nat.mul_comm, pow_mul]

theorem odd_change (D d : F) (k : ℕ) (hd : d ≠ 0) :
    -(D^(2*k+1) * d * ((-D)/d)^(2*k+1)) = (D^(2*k+1) / d^k)^2 := by
  rw [div_pow, div_pow, pow_succ (-D), pow_mul (-D), neg_sq]
  field_simp
  ring

/-- The determinant of the matrix of trace multiplication by a + b√p,
    on the basis (1, √p). -/
def traceBlock (p a b : F) : F := (2*a)*(2*p*a) - (2*p*b)^2

theorem factor_block (p a b : F) :
    traceBlock p a b = 4*p*(a^2-p*b^2) := by
  unfold traceBlock
  ring

theorem original_det (p : F) :
    -(traceBlock p p p * (traceBlock p (-1) 0)^2) = 64*p^5*(p-1) := by
  simp only [factor_block]
  ring

theorem shifted_det (p : F) :
    -(traceBlock p (2*p^3) (p^3+p^2) * (traceBlock p (-p^2) (-p))^2)
      = (8*p^7*(p-1)^2)^2 := by
  simp only [factor_block]
  ring

theorem values :
    (64*(2:ℕ)^5*(2-1) = 2^11) ∧
    (64*(3:ℕ)^5*(3-1) = 3^5*128) ∧
    (8*(2:ℕ)^7*(2-1)^2 = 1024) ∧ (8*(3:ℕ)^7*(3-1)^2 = 69984) := by
  decide

end Det
end GaussCube
