import KSFullSigmaTwist

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

variable {H : AddSubgroup Period}

structure CharacterOn (H : AddSubgroup Period) where
  F : H → Pair → ℂ
  unit : ∀ a z, F a z ≠ 0
  cont : ∀ a, Continuous (F a)
  add : ∀ a b z, F (a+b) z = F a (z+displacement b.val)*F b z

structure Repeats (H : AddSubgroup Period) where
  n : ℕ
  positive : 0<n
  member : ∀ a : Period, n • a ∈ H

def someScale (H : AddSubgroup Period) [Finite (Period ⧸ H)] : Repeats H :=
  ⟨Classical.choose (finiteSubgroup H),(Classical.choose_spec (finiteSubgroup H)).1,
   (Classical.choose_spec (finiteSubgroup H)).2⟩

def scaledLine (h : CharacterOn H) (k : Repeats H) : Line where
  F a z := h.F ⟨k.n • a,k.member a⟩ ((k.n:ℂ) • z)
  unit _ _ := h.unit _ _
  cont _ := (h.cont _).comp ((dilation k.n k.positive).continuous)
  add a b z := by
    let u : H := ⟨k.n • a,k.member a⟩
    let v : H := ⟨k.n • b,k.member b⟩
    have w : (⟨k.n • (a+b), k.member (a+b)⟩ : H) = u+v :=
      Subtype.ext (smul_add k.n a b)
    rw [w,h.add,smul_add,show displacement v.val = _ from repeatPeriod k.n b]

def carries (T : Period → Pair → R2) (h : CharacterOn H) (w : Pair → Column) : Prop :=
  (∀ i, Differentiable ℂ (fun z => w z i)) ∧ (∃ z, w z ≠ 0) ∧
  ∀ a : H, ∀ z, T a.val z *ᵥ w z = h.F a z • w (z+displacement a.val)

def scaledVector (k : Repeats H) (w : Pair → Column) (z : Pair) := w ((k.n:ℂ) • z)

theorem scaledLive (k : Repeats H) (w : Pair → Column) (nz : ∃ z, w z ≠ 0) :
    ∃ z, scaledVector k w z ≠ 0 := by
  obtain ⟨z,h⟩ := nz
  have t : (k.n:ℂ) ≠ 0 := by exact_mod_cast k.positive.ne'
  exact ⟨(k.n:ℂ)⁻¹ • z,by rw [scaledVector,smul_inv_smul₀ t];exact h⟩

theorem originalStable (j : Bool) (h : CharacterOn H) (w : Pair → Column)
    (s : carries (before j).pull h w) (k : Repeats H) :
    2*(2*(scaledLine h k).dx + (scaledLine h k).dy) < (k.n:ℤ)^2 := by
  apply stable j k.n k.positive (scaledLine h k) (scaledVector k w) _ (scaledLive k w s.2.1)
  refine ⟨fun i => (s.1 i).comp ((dilation k.n k.positive).differentiable),?_⟩
  intro a z
  have t := s.2.2 ⟨k.n • a,k.member a⟩ ((k.n:ℂ) • z)
  rw [scaledVector,scaledVector,smul_add,←repeatPeriod]
  exact t

theorem liftedStable (j : Bool) (h : CharacterOn H) (w : Pair → Column)
    (s : carries (mid j).twist h w) (k : Repeats H) :
    (scaledLine h k).dx + (scaledLine h k).dy < 0 := by
  apply stableTwist j k.n k.positive (scaledLine h k) (scaledVector k w) _ (scaledLive k w s.2.1)
  refine ⟨fun i => (s.1 i).comp ((dilation k.n k.positive).differentiable),?_⟩
  intro a z
  have t := s.2.2 ⟨k.n • a,k.member a⟩ ((k.n:ℂ) • z)
  rw [scaledVector,scaledVector,smul_add,←repeatPeriod]
  exact t

theorem onAllFiniteCovers (j : Bool) (H : AddSubgroup Period) [Finite (Period ⧸ H)]
    (h : CharacterOn H) (w : Pair → Column) :
    let k := someScale H
    (carries (before j).pull h w →
      2*(2*(scaledLine h k).dx + (scaledLine h k).dy) < (k.n:ℤ)^2) ∧
    (carries (mid j).twist h w → (scaledLine h k).dx + (scaledLine h k).dy < 0) :=
  ⟨fun s => originalStable j h w s _,fun s => liftedStable j h w s _⟩

end
end KSDegree