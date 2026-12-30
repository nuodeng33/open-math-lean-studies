module

public import LogRank.ArcGateTwist

/-! Each output projection closes the corresponding weighted multiplication before switching. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

def pairL (Z : Type) (d : ℕ) : Key Z d × Duo Z d ≃ Duo Z d × Key Z d :=
  (prodAssoc _ _ _).symm

def pairR (Z : Type) (d : ℕ) : Key Z d × Duo Z d ≃ Key Z d × Duo Z d :=
  ⟨fun p => (p.2.1,p.1,p.2.2),fun p => (p.2.1,p.1,p.2.2),fun _ => rfl,fun _ => rfl⟩

def pairBoth (Z : Type) (d : ℕ) : Duo Z d × Duo Z d ≃ Duo Z d × Duo Z d :=
  ⟨fun p => ((p.1.1,p.2.1),p.1.2,p.2.2),fun p => ((p.1.1,p.2.1),p.1.2,p.2.2),
    fun _ => rfl,fun _ => rfl⟩

omit [Fintype Z] in
theorem as_twistL (M : Bi Z d) : liftL M = twist (pairL Z d) 1 M := by
  ext ⟨i,j⟩ ⟨⟨a,b⟩,c⟩
  change _ = twist _ _ _ _ (pairL Z d (a,b,c))
  rw [twist_at,Matrix.one_apply]
  rfl

omit [Fintype Z] in
theorem as_twistR (M : Bi Z d) : liftR M = twist (pairR Z d) 1 M := by
  ext ⟨i,j⟩ ⟨a,b,c⟩
  change _ = twist _ _ _ _ (pairR Z d (b,a,c))
  rw [twist_at,Matrix.one_apply]
  rfl

theorem moveL (G J A : Op Z d) (M : Bi Z d) :
    kronecker G G * liftL M * kronecker (kronecker J J) A =
      twist (pairL Z d) (G*J) (G*M*kronecker J A) := by
  rw [as_twistL,twist_out,Matrix.mul_one]
  apply twist_in
  intro p q
  change J p.1 q.1 * J p.2.1 q.2.1 * A p.2.2 q.2.2 =
    J p.1 q.1 * (J p.2.1 q.2.1 * A p.2.2 q.2.2)
  exact mul_assoc _ _ _

theorem moveR (G J A : Op Z d) (M : Bi Z d) :
    kronecker G G * liftR M * kronecker A (kronecker J J) =
      twist (pairR Z d) (G*J) (G*M*kronecker A J) := by
  rw [as_twistR,twist_out,Matrix.mul_one]
  apply twist_in
  intro p q
  change A p.2.1 q.2.1 * (J p.1 q.1 * J p.2.2 q.2.2) =
    J p.1 q.1 * (A p.2.1 q.2.1 * J p.2.2 q.2.2)
  exact mul_left_comm _ _ _

theorem moveBoth (G J : Op Z d) (M : Bi Z d) :
    kronecker G G * liftBoth M * kronecker (kronecker J J) (kronecker J J) =
      twist (pairBoth Z d) (G*M*kronecker J J) (G*M*kronecker J J) := by
  rw [show liftBoth M = twist (pairBoth Z d) M M from rfl,twist_out]
  apply twist_in
  intro p q
  change J p.1.1 q.1.1 * J p.2.1 q.2.1 * (J p.1.2 q.1.2 * J p.2.2 q.2.2) =
    J p.1.1 q.1.1 * J p.1.2 q.1.2 * (J p.2.1 q.2.1 * J p.2.2 q.2.2)
  ring

end GateProof

end LogRank.Square.Fast.Arc
