import TransportClosed
import Mathlib.Topology.Connected.PathConnected
open Set Filter Topology
namespace MF01.Transport
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem pathComponentHomeo (e : X ≃ₜ Y) (S : Set X) (x : X) :
    e '' pathComponentIn S x = pathComponentIn (e '' S) (e x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (show JoinedIn S x z from hz).map e.continuous.continuousOn
  · intro hy
    have h : JoinedIn (e '' S) (e x) y := hy
    have hm := h.map e.symm.continuous.continuousOn
    have hS : e.symm '' (e '' S) = S := by
      rw [← image_comp]
      simp
    rw [hS,e.symm_apply_apply] at hm
    exact ⟨e.symm y,hm,e.apply_symm_apply y⟩

#print axioms pathComponentHomeo
end MF01.Transport
