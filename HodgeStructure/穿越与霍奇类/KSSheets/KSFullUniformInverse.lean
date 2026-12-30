import KSFullUniformSeparate

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

open scoped Classical
variable (p : V) (i : I) (v : J → Gaussian)

def translate (z : V) (j : J) := z i + p i - complex (v j)
def fixed : Set J := {j | p i = complex (v j)}
def reciprocal (z : V) (j : J) :=
  if j ∈ fixed p i v then 0 else (translate p i v z j)⁻¹

theorem translated : uniform (translate p i v) := by
  filter_upwards [KSGerm.component i] with z h
  intro j
  exact ⟨(h.1.add (contDiffAt_const (c:=p i))).sub (contDiffAt_const (c:=complex (v j))),
    (h.2.add (differentiableAt_const _)).sub (differentiableAt_const _)⟩

theorem nearby : ∀ᶠ z in 𝓝 0, ∀ j, j ∉ fixed p i v → translate p i v z j ≠ 0 := by
  filter_upwards [shifted p i] with z h
  exact fun j q => sub_ne_zero.mpr (h _ q)

theorem inverted : uniform (reciprocal p i v) := by
  filter_upwards [translated p i v,nearby p i v] with z h k
  intro j
  by_cases r : j ∈ fixed p i v
  · simp only [reciprocal,ite_eq_left r]
    exact ⟨contDiffAt_const,differentiableAt_const _⟩
  simp only [reciprocal,ite_eq_right r]
  exact ⟨(h j).1.inv (k j r),(h j).2.inv (k j r)⟩

def X := mk (translated p i v)
def inv := mk (inverted p i v)

theorem disjoint : X p i v * inv p i v = 1 - e (fixed p i v) := by
  apply (equal (h:=(translated p i v).mul (inverted p i v))
    (k:=(constant (1:J → ℂ)).sub (constant (indicator (fixed p i v))))).mpr
  filter_upwards [nearby p i v] with z t
  funext j
  by_cases h : j ∈ fixed p i v
  · simp [indicator,reciprocal,h]
  simp [indicator,reciprocal,h,t j h]

theorem centered {j : J} (h : j ∈ fixed p i v) : proj j (X p i v) = KSGerm.X i := by
  rw [X,evaluate,KSGerm.X,KSGerm.equal]
  apply Eventually.of_forall
  intro z
  change z i + p i - complex (v j) = z i
  rw [show p i = complex (v j) from h,add_sub_cancel_right]

end
end KSUniform