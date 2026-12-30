import KSFinalGapAverage

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion Layer

def tensorMap : Packet →ₗ[ℚ] Arr where
  toFun p := Signal.array₄ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tensor_inj : Function.Injective tensorMap := by
  intro p q h
  funext i j k l
  exact congrFun h ![i,j,k,l]

def packetEnergy (G : Energy ℚ Arr) : Energy ℚ Packet :=
  pull (symmetric G) tensorMap tensor_inj

theorem packet_val (G : Energy ℚ Arr) (p q : Packet) :
    (packetEnergy G).B p q=(symmetric G).B (tensorMap p) (tensorMap q) := rfl

theorem transposed (G : Energy ℚ Arr) (p : Packet)
    (σ : Perms) (f : Packet →ₗ[ℚ] Packet) (hp : f p = -p)
    (he : ∀ q, tensorMap (f q)=perm σ (tensorMap q)) (q : Packet) :
    (packetEnergy G).B p (f q)= -(packetEnergy G).B p q := by
  have hh : (packetEnergy G).B (f p) (f q)=(packetEnergy G).B p q := by
    rw [packet_val,packet_val,he,he,Gap.invariant]
  rw [hp,map_neg,LinearMap.neg_apply] at hh
  exact (neg_neg _).symm.trans (congrArg Neg.neg hh)

theorem exchange_first (G : Energy ℚ Arr) (p : Packet) (hp : Alt p) (q : Packet) :
    (packetEnergy G).B p (exchange₁ q)= -(packetEnergy G).B p q := by
  apply transposed G p (Equiv.swap 0 1)
  · exact funext fun i => funext fun j => funext fun k => funext fun l => hp.first i j k l
  intro r
  rfl

theorem exchange_second (G : Energy ℚ Arr) (p : Packet) (hp : Alt p) (q : Packet) :
    (packetEnergy G).B p (exchange₂ q)= -(packetEnergy G).B p q := by
  apply transposed G p (Equiv.swap 1 2)
  · exact funext fun i => funext fun j => funext fun k => funext fun l => hp.middle i j k l
  intro r
  rfl

theorem exchange_third (G : Energy ℚ Arr) (p : Packet) (hp : Alt p) (q : Packet) :
    (packetEnergy G).B p (exchange₃ q)= -(packetEnergy G).B p q := by
  apply transposed G p (Equiv.swap 2 3)
  · exact funext fun i => funext fun j => funext fun k => funext fun l => hp.last i j k l
  intro r
  rfl

theorem normalize (G : Energy ℚ Arr) (p : Packet) (hp : Alt p) (q : Packet) :
    (packetEnergy G).B p ((24:ℚ)⁻¹ • alt q)=(packetEnergy G).B p q := by
  let u := q - exchange₁ q - exchange₃ q + exchange₁ (exchange₃ q)
  let v := u + exchange₂ (exchange₁ (exchange₃ (exchange₂ u)))
  have he : alt q=v - exchange₂ v + exchange₃ (exchange₂ v) := rfl
  rw [he,map_smul,smul_eq_mul]
  simp only [v,u,map_add,map_sub,exchange_first G p hp,exchange_second G p hp,exchange_third G p hp]
  ring

end Gap
end
end KSFinal
