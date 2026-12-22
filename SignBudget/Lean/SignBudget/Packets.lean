module

public import SignBudget.Statement
public import SignBudget.PowerTest

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

namespace RationalTest
open Finset

/-- The pair (k,w) stands for the unique positive k-th root of w.
Only `height` and the final readout extract roots. -/
abbrev Packet := ℕ ×ₗ ℝ
def power (v : Packet) := (ofLex v).1
def raw (v : Packet) := (ofLex v).2
def height (v : Packet) := raw v ^ (↑(power v):ℝ)⁻¹
def Valid (v : Packet) := 0 < power v ∧ 0 < raw v

def packet (L : ℕ) (f : Poly) (i j h : ℕ) : Packet :=
  toLex (j-i, (L:ℝ) * |f.coeff i| / |f.coeff j| / (2^h)^(j-i))

def table (L : ℕ) (f : Poly) : Finset Packet :=
  (range (L+1)).biUnion fun i =>
    ((range (L+1)).filter fun j => i < j ∧ f.coeff i ≠ 0 ∧ f.coeff j ≠ 0).biUnion fun j =>
      (range (2*L+1)).image (packet L f i j)

def double (v : Packet) := toLex (power v, (2:ℝ)^power v * raw v)
def full (L : ℕ) (f : Poly) := table L f ∪ (table L f).image double

variable {L : ℕ} {f : Poly} {v w : Packet} {r : ℕ} {F : Form r}

theorem Valid.pos (h : Valid v) : 0 < height v := Real.rpow_pos_of_pos h.2 _
theorem Valid.eq (h : Valid v) : height v ^ power v = raw v :=
  Real.rpow_inv_natCast_pow h.2.le h.1.ne'

theorem Valid.double (h : Valid v) : Valid (RationalTest.double v) :=
  ⟨h.1,mul_pos (by positivity) h.2⟩

theorem height_double (h : Valid v) : height (double v) = 2*height v := by
  apply (pow_left_inj₀ h.double.pos.le (mul_nonneg (by norm_num) h.pos.le) h.1.ne').mp
  have e : height (double v) ^ power v = (2:ℝ)^power v * raw v := h.double.eq
  rw [e,mul_pow,h.eq]

theorem valid_table (hL : 0 < L) (hv : v ∈ table L f) : Valid v := by
  simp only [table,mem_biUnion,mem_filter,mem_image] at hv
  obtain ⟨i,_,j,⟨_,hij,hi,hj⟩,h,_,rfl⟩ := hv
  unfold Valid power raw packet
  simp only [ofLex_toLex]
  exact ⟨Nat.sub_pos_of_lt hij,by positivity⟩

theorem valid_full (hL : 0 < L) (hv : v ∈ full L f) : Valid v := by
  rcases mem_union.mp hv with h|h
  · exact valid_table hL h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact (valid_table hL hu).double

theorem height_packet (L : ℕ) (f : Poly) (i j h : ℕ) (hij : i < j) :
    height (packet L f i j h) = pairScale L f i j / 2^h := by
  unfold height raw power packet pairScale
  simp only [ofLex_toLex]
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) (Nat.sub_pos_of_lt hij).ne']

theorem table_image (L : ℕ) :
    (table L f).image height = thresholds L (fun _ => f) := by
  ext y
  simp only [table,thresholds,mem_image,mem_biUnion,mem_filter]
  constructor
  · rintro ⟨_,⟨i,hi,j,hj,h,hh,rfl⟩,rfl⟩
    exact ⟨0,by simp,i,hi,j,hj,h,hh,(height_packet L f i j h hj.2.1).symm⟩
  · rintro ⟨_,_,i,hi,j,hj,h,hh,rfl⟩
    exact ⟨_,⟨i,hi,j,hj,h,hh,rfl⟩,height_packet L f i j h hj.2.1⟩

theorem full_image (hL : 0 < L) :
    (full L f).image height = strictThresholds L (fun _ => f) := by
  rw [full,image_union,strictThresholds,← table_image L,image_image,image_image]
  congr 1
  exact image_congr fun v hv => height_double (valid_table hL hv)

/-- The non-strict ordering of the candidates uses integer powers. -/
def prior (v w : Packet) : Prop := raw v ^ power w ≤ raw w ^ power v

theorem prior_iff (hv : Valid v) (hw : Valid w) : prior v w ↔ height v ≤ height w := by
  rw [← pow_le_pow_iff_left₀ hv.pos.le hw.pos.le (Nat.mul_ne_zero hv.1.ne' hw.1.ne'),
    pow_mul, mul_comm (power v), pow_mul,hv.eq,hw.eq]
  rfl

def good (F : Form r) (L : ℕ) (f : Poly) : Finset Packet :=
  (full L f).filter fun v => comparePower F (power v) (raw v) = true

theorem good_image (hr : 0 < r) (hF : ∀ z, 0 ≤ MvPolynomial.eval z F)
    (hL : 0 < L) :
    (good F L f).image height =
      acceptedStrict L (fun _ => f) (accept (pencil F) (startVec F)) := by
  rw [acceptedStrict,← full_image hL]
  ext u
  simp only [good,mem_image,mem_filter]
  constructor
  · rintro ⟨v,⟨hv,ha⟩,rfl⟩
    have h := valid_full hL hv
    refine ⟨⟨v,hv,rfl⟩,h.pos,(test_iff hr hF _).mpr ?_⟩
    apply (comparePower_iff hr hF h.1 h.pos).mp
    rwa [h.eq]
  · rintro ⟨⟨v,hv,rfl⟩,_,ha⟩
    have h := valid_full hL hv
    refine ⟨v,⟨hv,?_⟩,rfl⟩
    rw [← h.eq]
    exact (comparePower_iff hr hF h.1 h.pos).mpr ((test_iff hr hF _).mp ha)

end RationalTest
end SignBudget.Pencil
