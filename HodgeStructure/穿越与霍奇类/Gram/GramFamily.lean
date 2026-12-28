import GramChart

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A family of polynomial matrices, with all variables still present. -/
def raw (q : ℕ) (N E M : Matrix ι ι K) : Matrix ι ι (RingAt K q) :=
  (emb K q).mapMatrix N + (X : RingAt K q) • (emb K q).mapMatrix E +
    C (t K q) • (emb K q).mapMatrix M

def φ (K : Type) [Field K] (q : ℕ) := (loc K q).comp (emb K q)

def center (q : ℕ) (N E : Matrix ι ι K) : Matrix ι ι (OpenAt K q) :=
  inv K q • (φ K q).mapMatrix N + (φ K q).mapMatrix E

def matrix (q : ℕ) (N E M : Matrix ι ι K) : Matrix ι ι (OpenAt K q) :=
  center q N E + shift K q • (inv K q • (φ K q).mapMatrix M)

theorem comp_matrix {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]
    (a : S →+* U) (b : R →+* S) (A : Matrix ι ι R) :
    a.mapMatrix (b.mapMatrix A) = (a.comp b).mapMatrix A := rfl

theorem cleared (q : ℕ) (N E M : Matrix ι ι K) :
    (loc K q).mapMatrix (raw q N E M) =
    loc K q (X^1) • matrix q N E M := by
  rw [raw,matrix,center,shift,pow_one,map_add,map_add,map_scale,map_scale,
    comp_matrix,comp_matrix,comp_matrix,smul_add,smul_add,smul_smul,unit,one_smul,
    smul_comm (loc K q X) (loc K q (C (t K q))),smul_smul (loc K q X) (inv K q),unit,one_smul]
  rfl

theorem restrict (q : ℕ) (N E M : Matrix ι ι K) :
    (bd K q).mapMatrix (raw q N E M) =
      (base K q).mapMatrix N + t K q • ((base K q).mapMatrix M + t K q • 0) := by
  have h : (bd K q).comp (emb K q) = base K q := by
    ext a
    simp [bd,emb]
  rw [raw,map_add,map_add,map_scale,map_scale,comp_matrix,comp_matrix,comp_matrix,h]
  simp [bd]

theorem center_idem {N E : Matrix ι ι K}
    (hn : N*N=0) (he : E*E=E) (hl : E*N=N) (hr : N*E=0) (q : ℕ) :
    IsIdempotentElem (center q N E) := by
  unfold IsIdempotentElem center
  rw [add_mul,mul_add,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,← map_mul,← map_mul,← map_mul,← map_mul,hn,he,hl,hr,map_zero]
  simp

theorem center_trace {N E : Matrix ι ι K} (hn : trace N = 0) (q : ℕ) :
    trace (center q N E) = loc K q (emb K q (trace E)) := by
  rw [center,Matrix.trace_add,Matrix.trace_smul,← map_trace,← map_trace,hn,map_zero,
    smul_zero,zero_add]
  rfl

theorem reduce (q : ℕ) (N E M : Matrix ι ι K) :
    let p := Ideal.Quotient.mk (Ideal.span {shift K q})
    p.mapMatrix (matrix q N E M) = p.mapMatrix (center q N E) := by
  intro p
  have hv : p (shift K q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [matrix,map_add,map_scale,hv]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,zero_mul,add_zero]

/-- Explicit realization of the hypotheses.  No pole or trace
assertion for a lifted projector is supplied to this construction. -/
def chart [CharZero K] {N E : Matrix ι ι K} (M : Matrix ι ι K)
    (hn : N*N=0) (he : E*E=E) (hl : E*N=N) (hr : N*E=0)
    (htr : trace N = 0) (q : ℕ) : Input N M 1 q where
  R := RingAt K q
  S := OpenAt K q
  T := Fibre K q
  torsion := torsion K q
  half := half K q
  loc := loc K q
  inj := inject K q
  bd := bd K q
  base := base K q
  u := X
  van := by simp [bd]
  t := t K q
  stop := stop K q
  alive := alive K q
  B := raw q N E M
  A := matrix q N E M
  E := center q N E
  H := 0
  raw := cleared q N E M
  start := restrict q N E M
  U := Matrix ι ι (OpenAt K q ⧸ Ideal.span {shift K q})
  special := (Ideal.Quotient.mk (Ideal.span {shift K q})).mapMatrix
  kernel_pow := specialization_nil (shift_stop K q)
  central := center_idem hn he hl hr q
  actual := reduce q N E M
  rank := emb K q (trace E)
  rank0 := center_trace htr q

end BoundaryGram
end
