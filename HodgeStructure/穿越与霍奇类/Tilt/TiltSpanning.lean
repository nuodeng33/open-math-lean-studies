import MotionPencil
import Mathlib.Algebra.Field.ZMod
import TiltRecovery
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace TiltChoice
open Matrix Finset
noncomputable section
open PeriodMotion

abbrev BitSpace := Point × Point

def axis (i : Fin 20) : BitSpace := (phase i.castSucc,displace i.castSucc)

def ask (i : Idx) : BitSpace →ₗ[ZMod 2] ZMod 2 where
  toFun p := pairing (phase i) p.2 + pairing (displace i) p.1
  map_add' p q := by
    simp only [Prod.snd_add,Prod.fst_add,addPairing]
    ring
  map_smul' a p := by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl|rfl
    · simp [pairing]
    · simp

theorem last_all (i : Fin 20) : ask (Fin.last 20) (axis i) = 1 := by
  change pairing _ (displace i.castSucc) + pairing _ (phase i.castSucc) = _
  rw [pairingCom (displace _)]
  exact tableOff _ _ i.castSucc_ne_last

theorem axis_ask (i j : Fin 20) :
    ask i.castSucc (axis j) = if i = j then 0 else 1 := by
  change pairing _ (displace j.castSucc) + pairing _ (phase j.castSucc) = _
  rw [pairingCom (displace _)]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact (show ∀ x : ZMod 2, x+x=0 by decide) _
  · rw [ite_eq_right h]
    exact tableOff _ _ (Fin.castSucc_injective 20 |>.ne (Ne.symm h))

def dualBit (i : Fin 20) := ask (Fin.last 20) - ask i.castSucc

theorem bit_kronecker (i j : Fin 20) : dualBit i (axis j) = if i = j then 1 else 0 := by
  rw [dualBit, LinearMap.sub_apply,last_all,axis_ask]
  split <;> simp

theorem full_bits : Submodule.span (ZMod 2) (Set.range axis) = ⊤ := by
  have h : LinearIndependent (ZMod 2) axis := by
    rw [Fintype.linearIndependent_iff]
    intro a he i
    have hm := congrArg (dualBit i) he
    simpa [map_sum,bit_kronecker,mul_ite] using hm
  refine h.span_eq_top_of_card_eq_finrank ?_
  rw [Module.finrank_prod,Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]

end
end TiltChoice
