module

public import StructureCompetition.BinaryForms.CountFrequency

/-! Every nonconstant local maximum is a highest harmonic with some phase. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {s : ℝ}

theorem wave_of_frequency (hp : Form d P) (hs : Active d P s)
    (hf : ∀ x, traceForm d P x=traceForm d P s*cos (d*(x-s))) :
    ∃ a, P=wave d a := by
  rcases hs.sign with he|he
  · refine ⟨-(d:ℝ)*s,trace_ext hp (wave_form _ _) (fun x _ => ?_)⟩
    rw [hf,he,one_mul,wave_trace,show -(d:ℝ)*s+d*x=d*(x-s) by ring]
  refine ⟨π-(d:ℝ)*s,trace_ext hp (wave_form _ _) (fun x _ => ?_)⟩
  rw [hf,he,neg_one_mul,wave_trace,show π-(d:ℝ)*s+d*x=d*(x-s)+π by ring,cos_add_pi]

theorem LocalMaximum.is_wave (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 3≤d) :
    ∃ a, P=wave d a := by
  obtain ⟨S,w,h⟩ := hm.balanced
  obtain ⟨s,hs⟩ := h.nonempty
  have ht := h.sign _ hs
  obtain ⟨u,hu,hf⟩ := hm.frequency hn hd ht
  have hl := frequency_lower h ht hu hf
  rw [h.full hm hn hd] at hl
  have he := le_antisymm (frequency_upper h.form h.unit.le hn ht hu hf) hl
  rw [he] at hf
  exact wave_of_frequency h.form ht hf

theorem GlobalMaximum.is_wave (hg : GlobalMaximum d P) (hd : 3≤d) :
    ∃ a, P=wave d a := by
  by_cases hn : Nonconstant d P
  · exact hg.localMax.is_wave hn hd
  obtain ⟨n,rfl,he⟩ := constant_maximum hg.localMax hn
  obtain ⟨h₁,h₂⟩ := radial_exception (show 2≤n by omega)
  rcases he with rfl|rfl
  · exact (h₁.2 hg).elim
  exact (h₂.2 hg).elim

end
end StructureCompetition.BinaryForms
