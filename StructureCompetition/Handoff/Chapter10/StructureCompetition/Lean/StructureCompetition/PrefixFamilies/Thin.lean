module

public import StructureCompetition.PrefixFamilies.Targets
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! PREFIX-CONTACT §3. Polynomial images with fewer parameters remain thin after taking closure. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open MvPolynomial
noncomputable section

abbrev CoeffFamily (m n : ℕ) := Fin n → MvPolynomial (Fin m) ℝ

def algebraicRange {m n : ℕ} (f : CoeffFamily m n) :=
  Set.range fun x : Fin m → ℝ => fun i => eval x (f i)

def smallImage {n : ℕ} (S : Set (Fin n → ℝ)) :=
  ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ y ∈ S, eval y P = 0

variable {m n : ℕ} {S T : Set (Fin n → ℝ)}

theorem dependent_range (f : CoeffFamily m n) (less : m < n) :
    smallImage (algebraicRange f) := by
  have bad : ¬ AlgebraicIndependent ℝ f := by
    intro h
    have bound := h.cardinalMk_le_trdeg
    simp only [trdeg_of_isDomain,Cardinal.mk_fin,Cardinal.lift_natCast,
      Nat.cast_le] at bound
    exact less.not_ge bound
  change ¬ Function.Injective (aeval f) at bad
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨p,q,eq,ne⟩ := bad
  refine ⟨p-q,sub_ne_zero.mpr ne,?_⟩
  rintro _ ⟨x,rfl⟩
  have g := congrArg (aeval x) eq
  rw [comp_aeval_apply,comp_aeval_apply] at g
  simp only [aeval_eq_eval] at g
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr g)

theorem smallImage.mono (h : smallImage S) (sub : T ⊆ S) : smallImage T := by
  obtain ⟨P,hp,h⟩ := h
  exact ⟨P,hp,fun y hy => h y (sub hy)⟩

theorem smallImage.union (hs : smallImage S) (ht : smallImage T) : smallImage (S ∪ T) := by
  obtain ⟨P,hp,h⟩ := hs
  obtain ⟨Q,hq,k⟩ := ht
  refine ⟨P*Q,mul_ne_zero hp hq,?_⟩
  intro x hx
  rw [map_mul]
  rcases hx with h'|k'
  · rw [h x h',zero_mul]
  rw [k x k',mul_zero]

theorem smallImage.closure (h : smallImage S) : smallImage (_root_.closure S) := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P,hp,?_⟩
  exact closure_minimal (show S ⊆ {y | eval y P = 0} from fun y hy => h y hy)
    (isClosed_eq (continuous_eval P) continuous_const)

theorem smallImage.no_open (h : smallImage S) (op : IsOpen T) (ne : T.Nonempty) :
    ¬ T ⊆ S := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨x,hx⟩ := ne
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp op x hx
  intro sub
  apply hp
  rw [ball_pi x he] at ball
  apply MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
  · intro i
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  intro y hy
  rw [h y (sub (ball hy)),map_zero]

end
end StructureCompetition.PrefixFamilies
