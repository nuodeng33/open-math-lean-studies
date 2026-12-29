module

public import RankCompetition.TR05.JetCircuitDigits

/-!
Realize all matrix columns by genuine homogeneous tangent columns in the native three factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

open RankCompetition.TR05.Group.Block Plane
variable {n : Fin d → ℕ} {S : Finset (Fin d)} {J : Type} {b : J → ℕ}

variable (T : Three S) (p : Full n) (e : I ≃ Fin (n T.z))

def native (y : I → ℝ[X]) (w : Seed (Fin (n T.x)) (Fin (n T.y))) : DataRow n S :=
  Function.update (Function.update (Function.update (0 : DataRow n S)
    T.x w.1.1) T.y w.1.2) T.z (fun j => y (e.symm j))

theorem all_three (f : DataRow n S) (i : I) (u : Fin (n T.x) × Fin (n T.y)) :
    (∏ j : S, f j (T.address p u.1 u.2 (e i) j)) = f T.x u.1 * (f T.y u.2 * f T.z (e i)) := by
  simp only [T.all,prod_insert,prod_singleton,mem_insert,mem_singleton,T.xy,T.xz,T.yz,
    not_false_eq_true,or_self,Three.address,Function.update_of_ne T.xy,Function.update_of_ne T.xz,
    Function.update_of_ne T.yz,Function.update_self]

theorem supply (hb : ∀ i, 0 < b i) (f : J → DataRow n S) (i : J)
    (y : I → ℝ[X]) (w : Seed (Fin (n T.x)) (Fin (n T.y))) (hi : f i = native T e y w) :
    Offers ((columns (raw n S) hb (reducedRow b f)).map (readBand T p e)) (b i) y w := by
  have all (l : S) (g : Fin (n l) → ℝ[X]) (k : ℕ) (hk : k < b i) :
      (fun j : I => fun u : Fin (n T.x) × Fin (n T.y) =>
        (∏ h : S, Function.update (f i) l g h (T.address p u.1 u.2 (e j) h)).coeff k) ∈
        (columns (raw n S) hb (reducedRow b f)).map (readBand T p e) :=
    ⟨_,grab hb f i k hk l g,rfl⟩
  constructor
  · intro j k hk
    convert all T.z (fun l => if l=e j then 1 else 0) k hk using 1
    funext r q
    rw [all_three]
    simp only [hi,native,Function.update_of_ne T.xy,Function.update_of_ne T.xz,
      Function.update_of_ne T.yz,Function.update_self, Equiv.apply_eq_iff_eq,Pi.single_apply]
    split <;> simp [line,term]
  · intro u k hk
    convert all T.x (fun a => C (u a)) k hk using 1
    funext r q
    rw [all_three]
    simp only [hi,native,Function.update_of_ne T.xy.symm,Function.update_of_ne T.xz.symm,
      Function.update_of_ne T.yz,Function.update_self,Equiv.symm_apply_apply,columnX,coeff_C_mul]
    rw [mul_comm (y r)]
  intro v k hk
  convert all T.y (fun a => C (v a)) k hk using 1
  funext r q
  rw [all_three]
  simp only [hi,native,Function.update_of_ne T.xy,Function.update_of_ne T.xz,
    Function.update_of_ne T.yz.symm,Function.update_self,Equiv.symm_apply_apply,columnY]
  rw [mul_left_comm,coeff_C_mul,mul_comm (y r)]

end Circuit

end RankCompetition.TR05.Jet
