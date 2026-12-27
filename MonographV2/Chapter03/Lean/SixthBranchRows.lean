import SixthBranchDifferential
import SixthPacketBranches
import SixthPacketSeriesLift
import SixthRatJetNaturality

/-! Convert the actual eleven sparse initial equations into a Jacobian
test which only involves their two terminal rows over dual numbers. -/
namespace MF25.ReflectionSixthPacket.Lift
open MvPolynomial RatJet RatJet.Sixth RatJet.Sixth.Solution RatJet.Sixth.Solution.Data
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

abbrev Column (A : Type) := Fin 11 → A
abbrev Family (K : Type) [Field K] := Fin 11 → MvPolynomial (Fin 11) K⟦X⟧
def pack {A : Type} (b : ℕ → A) (x : Column A) (j : ℕ) : A :=
  if h : j < 10 then x ⟨j,by omega⟩ else if j = 13 then x 10 else b j
def take {A : Type} (x : ℕ → A) (i : Fin 11) : A := if i.val < 10 then x i.val else x 13

theorem pack_fixed {A : Type} (b : ℕ → A) (x : Column A) : fixed b (pack b x) := by
  intro j hj ne
  rw [pack,dite_eq_right (by omega),ite_eq_right ne]

theorem pack_take {A : Type} {b x : ℕ → A} (hf : fixed b x) : pack b (take x) = x := by
  funext j
  by_cases h : j < 10
  · rw [pack,dite_eq_left h,take]
    exact ite_eq_left h
  · rw [pack,dite_eq_right h]
    by_cases eq : j=13
    · subst j; rfl
    · rw [ite_eq_right eq,hf j (by omega) eq]

theorem take_pack {A : Type} (b : ℕ → A) (x : Column A) : take (pack b x) = x := by
  funext i
  by_cases hi : i.val < 10
  · rw [take,ite_eq_left hi,pack,dite_eq_left hi]
  · have e : i=10 := Fin.ext (by change i.val=10;omega)
    rw [e]
    rfl

theorem pack_map {A B : Type} (f : A → B) (b : ℕ → A) (x : Column A) :
    f ∘ pack b x = pack (f ∘ b) (f ∘ x) := by
  funext j
  simp only [Function.comp_apply,pack]
  split_ifs <;> rfl

variable {K : Type} [Field K] [CharZero K]

def initial (b : ℕ → K) (r : RP) : MvPolynomial (Fin 11) K :=
  evalR 42 (pack (C ∘ b) X) r

theorem initial_eval {A : Type} [CommRing A] [Algebra ℚ A]
    (g : K →+* A) (b : ℕ → K) (x : Column A) (r : RP) :
    eval₂Hom g x (initial b r) = evalR 42 (pack (g ∘ b) x) r := by
  let φ := eval₂Hom g x
  let f : MvPolynomial (Fin 11) K →ₐ[ℚ] A := {φ with commutes' := φ.map_rat_algebraMap}
  have e₁ : f ∘ (C ∘ b) = g ∘ b := funext fun i => eval₂Hom_C _ _ _
  have e₂ : f ∘ X = x := funext fun i => eval₂Hom_X' _ _ _
  unfold initial
  exact (evalR_naturality 42 f _ r).trans (by rw [pack_map,e₁,e₂])

def Specializes (p : Family K) (D : Data) (b : ℕ → K) :=
  ∀ i, MvPolynomial.map PowerSeries.constantCoeff (p i) = initial b (D.row i)

theorem Specializes.eval {p : Family K} {D : Data} {b : ℕ → K}
    (hp : Specializes p D b) {A : Type} [CommRing A] [Algebra ℚ A]
    (g : K →+* A) (x : Column A) (i : Fin 11) :
    eval₂Hom (g.comp PowerSeries.constantCoeff) x (p i) =
      evalR 42 (pack (g ∘ b) x) (D.row i) := by
  rw [←eval₂Hom_map_hom,hp i,initial_eval]

def test (b : ℕ → K) (x v : Column K) : ℕ → DualNumber K :=
  pack (algebraMap K (DualNumber K) ∘ b) (along x v)

def Rigid (D : Data) (b : ℕ → K) (x : Column K) :=
  ∀ v : Column K, D.reduced (test b x v) → v 5 = 0 ∧ v 10 = 0

theorem Specializes.constant {p : Family K} {D : Data} {b : ℕ → K}
    (hp : Specializes p D b) {x : Column K} (h : D.rows (pack b x)) (i : Fin 11) :
    eval₂Hom PowerSeries.constantCoeff x (p i) = 0 :=
  (hp.eval (RingHom.id K) x i).trans (h i)

theorem test_injective (D : Data) (b : ℕ → K) (x : Column K)
    (valid : D.valid (DualNumber K)) (h : Rigid D b x)
    (hz : D.rows (test b x 0)) (v : Column K) (hv : D.rows (test b x v)) : v=0 := by
  let B := algebraMap K (DualNumber K) ∘ b
  let a : D.Solutions B := ⟨test b x v,pack_fixed _ _,hv⟩
  let c : D.Solutions B := ⟨test b x 0,pack_fixed _ _,hz⟩
  obtain ⟨he,hw⟩ := h v ((valid _).mp hv).2
  have eq : a = c := by
    apply (D.eliminate B valid).injective
    apply Subtype.ext
    change (jet (x 5) (v 5),jet (x 10) (v 10)) = (jet (x 5) 0,jet (x 10) 0)
    rw [he,hw]
  have keys : take (pack B (along x v)) = take (pack B (along x 0)) :=
    congrArg (fun y : D.Solutions B => take y.val) eq
  rw [take_pack,take_pack] at keys
  exact funext fun i => congrArg TrivSqZeroExt.snd (congrFun keys i)

theorem simple_rows {D : Data} {b : ℕ → K} {p : Family K} (hp : Specializes p D b)
    (valid : D.valid (DualNumber K)) {x : Column K} (h : D.rows (pack b x)) (hr : Rigid D b x) :
    ((Adic.tangent p x).map PowerSeries.constantCoeff).det ≠ 0 := by
  have e : (Adic.tangent p x).map PowerSeries.constantCoeff =
      matrix PowerSeries.constantCoeff p x := by
    ext i j
    exact compare_coeff x _
  rw [e]
  apply simple_of_dual _ _ _ (hp.constant h)
  have dual (v : Column K) (i : Fin 11) :
      eval₂Hom (scalar PowerSeries.constantCoeff) (along x v) (p i) =
        evalR 42 (test b x v) (D.row i) := hp.eval (algebraMap K (DualNumber K)) _ i
  have hz : D.rows (test b x 0) := by
    intro i
    rw [← dual,expansion,hp.constant h]
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    rfl
  exact fun v hv => test_injective D b x valid hr hz v (fun i => (dual v i).symm.trans (hv i))

theorem unique_rows {D : Data} {b : ℕ → K} {p : Family K} (hp : Specializes p D b)
    (valid : D.valid (DualNumber K)) {x : Column K} (h : D.rows (pack b x)) (hr : Rigid D b x) :
    ∃! z : Column K⟦X⟧, (∀ i, PowerSeries.constantCoeff (z i)=x i) ∧
      ∀ i, MvPolynomial.eval z (p i)=0 :=
  Adic.series_implicit p x (fun i => (compare_coeff x _).trans (hp.constant h i))
    (simple_rows hp valid h hr)

#print axioms initial_eval
#print axioms test_injective
#print axioms simple_rows
#print axioms unique_rows
end
end MF25.ReflectionSixthPacket.Lift
