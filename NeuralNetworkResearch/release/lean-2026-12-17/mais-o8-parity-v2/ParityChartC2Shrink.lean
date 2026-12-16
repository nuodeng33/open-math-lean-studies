import ParityChartC2LocalFinal

/-! # Shrinking the initial amplitude preserves the same physical history chart. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set
variable {ι : Type}

def shrink (D : Dynamics ι) (R : ℝ) (hR : 0 < R) : Dynamics ι :=
  { D with R := R, hR := hR }

theorem shrink_slab_subset {D : Dynamics ι} {R : ℝ} (hR : 0 < R) (h : R≤D.R) :
    slab (shrink D R hR) ⊆ slab D :=
  fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans h⟩,hz.2⟩

theorem Local.shrink {D : Dynamics ι} (L : Local D) {R : ℝ} (hR : 0 < R) (h : R≤D.R) :
    Local (History.shrink D R hR) := by
  have hm := shrink_slab_subset hR h
  refine ⟨fun a u hu => L.rad_maps a u (hm hu),fun a u hu => L.drift_size a u (hm hu),
    fun a u hu => L.inv_maps a u (hm hu),fun a u hu => L.right a u (hm hu),
    fun a u hu hv => L.left a u (hm hu) hv,fun a => (L.rc a).mono hm,
    fun a => (L.sc a).mono hm,fun a => (L.xc a).mono hm,
    fun a u v hu hv => L.base a u v (hm hu) (hm hv),
    fun a u v hu hv => L.transverse a u v (hm hu) (hm hv)⟩

theorem InverseControl.shrink {D : Dynamics ι} {C κ : ℝ} (L : InverseControl D C κ)
    {R : ℝ} (hR : 0 < R) (h : R≤D.R) :
    InverseControl (History.shrink D R hR) C κ := by
  have hm := shrink_slab_subset hR h
  exact ⟨L.hC,L.h0,L.h1,fun a u v hu hv => L.lip a u v (hm hu) (hm hv)⟩

#print axioms Local.shrink
#print axioms InverseControl.shrink

end MAIS.CoinLine.Parity.History
namespace MAIS.CoinLine.ParityChart


end MAIS.CoinLine.ParityChart
