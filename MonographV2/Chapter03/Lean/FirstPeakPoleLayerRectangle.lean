import SixthBranchExpressions
import SixthRatJetNaturality

/-! Two simultaneous lower bounds on an entire monomial support. No linear interpolation between valuations is assumed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 48000
def mass (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,j,m => w j*(m%64)+mass w n (j+1) (m/64)

def total (w : ℕ → ℕ) (m : ℕ) := mass w 43 0 m
def valid (w : ℕ → ℕ) (g : ℕ) (p : RP) := p.all (fun t => decide (g≤total w t.1))

def choose (l r : ℕ → ℕ) (a b : ℕ) (p q : Bool) (m : ℕ) : Bool :=
  (!p || decide (total l m=a)) && (!q || decide (total r m=b))

def face (l r : ℕ → ℕ) (a b : ℕ) (p q : Bool) (f : RP) :=
  f.filter (fun t => choose l r a b p q t.1)

variable {A K : Type} [CommRing A] [CommRing K]
    (l r : ℕ → ℕ) (u v : A) (x : ℕ → A)

def advance (i : ℕ) := u^l i*v^r i*x i

theorem monomial :
    ∀ n j m : ℕ, evalMKey (advance l r u v x) n j m=
      u^mass l n j m*v^mass r n j m*evalMKey x n j m
  | 0,_,_ => by simp [evalMKey,mass]
  | n+1,j,m => by
    rw [evalMKey,evalMKey,monomial n _ _,advance,mass,mass,pow_add,pow_add,pow_mul,pow_mul]
    ring

variable [Algebra ℚ A] [Algebra ℚ K]
def lower (a b : ℕ) : RP → A
  | [] => 0
  | (m,c)::f => algebraMap ℚ A c*u^(total l m-a)*v^(total r m-b)*evalMKey x 43 0 m+lower a b f

theorem decompose (a b : ℕ) : ∀ f : RP, valid l a f=true → valid r b f=true →
    value (advance l r u v x) f=u^a*v^b*lower l r u v x a b f
  | [],_,_ => by rw [lower,mul_zero];rfl
  | (m,c)::f,hl,hr => by
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl hr
    have e := decompose a b f hl.2 hr.2
    unfold value at e ⊢
    rw [evalR,e,lower,monomial]
    change algebraMap ℚ A c*(u^total l m*v^total r m*evalMKey x 43 0 m)+_=_
    have m0 : u^total l m=u^a*u^(total l m-a) := by rw [←pow_add,Nat.add_sub_of_le hl.1]
    have m1 : v^total r m=v^b*v^(total r m-b) := by rw [←pow_add,Nat.add_sub_of_le hr.1]
    rw [m0,m1]
    ring

def Place (φ : A →ₐ[ℚ] K) (p : Bool) (u : A) := φ u=if p then 0 else 1

theorem factor (φ : A →ₐ[ℚ] K) (p : Bool) (hp : Place φ p u) (n j : ℕ) (h : j≤n) :
    φ u^(n-j)=if !p || decide (n=j) then 1 else 0 := by
  rw [hp]
  cases p
  · simp
  by_cases e : n=j
  · simp [e]
  simp [e,zero_pow (show n-j≠0 by omega)]

theorem leading (φ : A →ₐ[ℚ] K) (a b : ℕ) (p q : Bool)
    (hu : Place φ p u) (hv : Place φ q v) :
    ∀ f : RP, valid l a f=true → valid r b f=true →
      φ (lower l r u v x a b f)=value (φ ∘ x) (face l r a b p q f)
  | [],_,_ => map_zero _
  | (m,c)::f,hl,hr => by
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl hr
    have e := leading φ a b p q hu hv f hl.2 hr.2
    rw [lower,map_add,e,map_mul,map_mul,map_mul,φ.commutes,map_pow,map_pow,
      evalMKey_naturality,factor u φ p hu _ _ hl.1,factor v φ q hv _ _ hr.1]
    unfold face
    rw [List.filter_cons,choose]
    cases (!p || decide (total l m=a)) <;> cases (!q || decide (total r m=b)) <;>
      simp [value,evalR]

#print axioms monomial
#print axioms decompose
#print axioms factor
#print axioms leading
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Weighted
