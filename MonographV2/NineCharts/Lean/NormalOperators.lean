import NormalBlock
import FirstRank.Core
import QuarterRankPhysicalFinal

/-! The original 15 by 10 odd blocks in the prescribed order. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Polynomial StagesB AffineB
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 20000

def rows₁ {R : Type} [CommRing R] (y : Fin 31 → R) (i : Fin 15) :=
  (F y).coeff (FirstRank.oddIndex i).val

def rows₂ {R : Type} [CommRing R] (y : Fin 31 → R) (i : Fin 15) :=
  G₀ y (QuarterRank.oddIndex i)

theorem map_rows₁ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Fin 31 → R) :
    f ∘ rows₁ y = rows₁ (f ∘ y) := by
  funext i
  rw [Function.comp_apply,rows₁,rows₁,←map_F,coeff_map]

theorem map_rows₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Fin 31 → R) :
    f ∘ rows₂ y = rows₂ (f ∘ y) :=
  funext fun i => congrFun (map_G f y) (QuarterRank.oddIndex i)

section
variable {E : Type} [CommRing E]

theorem normalBlock_apply (s : Routing) (c : Level) (hc : ∀ i, c i % 2 = bit (s i))
    (A : (Fin 31 → E[X]) → Fin 15 → E[X])
    (B : (Fin 31 → D₂ E) → Fin 15 → D₂ E)
    (ha : ∀ y, oneJet ∘ A y = B (oneJet ∘ y))
    (hb : ∀ a b y, combine a b ∘ B y = B (combine a b ∘ y))
    (x : Fin 21 → E) (v : Fin 10 → E) (i : Fin 15) :
    normalBlock s c hc A B ha hb x v i = (A (lift c (assemble s x v)) i).coeff 1 := rfl

def normal₁ (x : Fin 21 → E) : (Fin 10 → E) →ₗ[E] (Fin 15 → E) :=
  normalBlock (E:=E) route₁ src₁ (by decide +kernel) (rows₁ (R:=E[X])) (rows₁ (R:=D₂ E))
    (fun y => map_rows₁ (R:=E[X]) (S:=D₂ E) (oneJet (E:=E)) y)
    (fun a b y => map_rows₁ (R:=D₂ E) (S:=D₂ E)
      (MultiplicationBudget.BReflection.SourceDimension.combine (E:=E) a b) y) x

def normal₂ (x : Fin 21 → E) : (Fin 10 → E) →ₗ[E] (Fin 15 → E) :=
  normalBlock (E:=E) route₂ src₂ (by decide +kernel) (rows₂ (R:=E[X])) (rows₂ (R:=D₂ E))
    (fun y => map_rows₂ (R:=E[X]) (S:=D₂ E) (oneJet (E:=E)) y)
    (fun a b y => map_rows₂ (R:=D₂ E) (S:=D₂ E)
      (MultiplicationBudget.BReflection.SourceDimension.combine (E:=E) a b) y) x

theorem first_normal_apply (x : Fin 21 → E) (v : Fin 10 → E) (i : Fin 15) :
    normal₁ x v i = G₀ (assemble route₁ x v) (FirstRank.oddIndex i) := by
  have h : ∀ j : Fin 15, dst₁ (FirstRank.oddIndex j) % 2 = 1 := by decide +kernel
  rw [normal₁,normalBlock_apply,G₀,h]
  rfl

theorem second_normal_apply (x : Fin 21 → E) (v : Fin 10 → E) (i : Fin 15) :
    normal₂ x v i = H (assemble route₂ x v) (QuarterRank.oddIndex i) := by
  have h : ∀ j : Fin 15, dst₂ (QuarterRank.oddIndex j) % 2 = 1 := by decide +kernel
  rw [normal₂,normalBlock_apply,H,h]
  rfl

end

variable {E : Type} [Field E]

theorem defect_vector (A : (Fin 10 → E) →ₗ[E] (Fin 15 → E))
    (h : Module.finrank E (LinearMap.range A) < 10) :
    ∃ v, A v = 0 ∧ ∃ j, v j ≠ 0 := by
  by_contra! he
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    exact (show v = 0 from funext (he v hv))
  rw [LinearMap.finrank_range_of_inj hi] at h
  simp at h

#print axioms normal₁
#print axioms normal₂
#print axioms first_normal_apply
#print axioms second_normal_apply
#print axioms defect_vector
end
end MultiplicationBudget.BReflection.SourceDimension
