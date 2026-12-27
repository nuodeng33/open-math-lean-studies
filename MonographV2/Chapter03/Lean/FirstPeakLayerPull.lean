import FirstPeakLayerAtoms
import SixthRatJetNaturality
import SixthRatJetLiteral

/-! The leading term of an equation killed by an eighth-order thickening is read before passing to the residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
variable {A F K : Type} [CommRing A] [CommRing F] [CommRing K]
    [Algebra ℚ A] [Algebra ℚ F] [Algebra ℚ K]

theorem read_z (x : ℕ → A) (k : ℕ) (hk : k<64) : (zz k).read x=x 0^k := by
  have h := evalMKey_single x k hk 43 0 0 (by decide)
  change evalR 43 x [(k,1)]=_
  simpa using evalR_literal x 43 k 1 _ (by simpa using h : evalMKey x 43 0 k=x 0^k)

theorem read_entry (x : ℕ → A) (i n : ℕ) (hi : i<42) (hn : n<64) :
    (entry i n).read x=x 0^n*x (i+1) := value_atom x hi hn

theorem read_zero (x : ℕ → A) : O.read x=0 := rfl

theorem expr_map (f : A →ₐ[ℚ] F) (x : ℕ → A) : ∀ p : Expr,
    f (p.read x)=p.read (f ∘ x)
  | .lit p => evalR_naturality 43 f x p
  | .add p q => by rw [Expr.read,Expr.read,map_add,expr_map f x p,expr_map f x q]
  | .sub p q => by rw [Expr.read,Expr.read,map_sub,expr_map f x p,expr_map f x q]
  | .mul p q => by rw [Expr.read,Expr.read,map_mul,expr_map f x p,expr_map f x q]

structure Link (x : ℕ → A) (φ : A →ₐ[ℚ] F) (ψ : A →ₐ[ℚ] K) : Prop where
  nz : x 0≠0
  nil : φ (x 0)^(7+1)=0
  vanish : ψ (x 0)=0
  precision : ∀ a : A, φ a=0 → x 0^8 ∣ a

variable [IsDomain A] {x : ℕ → A} {φ : A →ₐ[ℚ] F} {ψ : A →ₐ[ℚ] K}
    (h : Link x φ ψ)
include h

theorem Link.leading {k : ℕ} (hk : k<8) (a : A) (e : φ (x 0)^k*φ a=0) :
    ψ a=0 := by
  obtain ⟨z,hz⟩ := h.precision (x 0^k*a) (by rw [map_mul,map_pow,e])
  rw [show 8=k+(8-k) by omega,pow_add,mul_assoc] at hz
  rw [mul_left_cancel₀ (pow_ne_zero _ h.nz) hz,map_mul,map_pow,h.vanish,zero_pow (by omega),zero_mul]

theorem Link.obtain_head (k n : ℕ) (hk : k+n<8) (c : ℚ) (p q : Expr) (r : RP)
    (shape : Expr.agrees 7 (num c*p) (zz n*(q+zz 1*Expr.lit r))=true)
    (zero : φ (x 0)^k*p.read (φ ∘ x)=0) : q.read (ψ ∘ x)=0 := by
  have e := Expr.eq_of_agrees (φ ∘ x) h.nil shape
  rw [Expr.read_mul,Expr.read_mul,Expr.read_add,Expr.read_mul,
    read_z _ _ (by omega : n<64),read_z _ 1 (by decide),pow_one,Function.comp_apply] at e
  have w : φ (x 0)^(k+n)*φ (q.read x+x 0*(Expr.lit r).read x)=0 := by
    rw [pow_add,mul_assoc,map_add,map_mul,expr_map,expr_map,←e,mul_left_comm,zero,mul_zero]
  have t := h.leading hk _ w
  rw [map_add,map_mul,h.vanish,zero_mul,add_zero,expr_map] at t
  exact t

#print axioms read_z
#print axioms expr_map
#print axioms Link.leading
#print axioms Link.obtain_head
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
