import BlockTraceOrbit

noncomputable section
namespace BlockTrace

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] {N w : R} {b : ℕ}
def tail (b : ℕ) (w S c : R) := w^(2*b)*(phase (w*S)^b-power 2 b w S*c)

theorem signal (hb : 2≤b) (h₂ : IsUnit (2:R)) (hu : IsUnit (b:R))
    (hw : w^(4*b)=0) (hn : IsNilpotent N) {c d : R}
    (hc : (2+w*(1+w^(b-2)*N))^b = (1+w*(1+w^(b-2)*N))*c +
        (w*(1+w^(b-2)*N))^b*d) :
    ∃ v, IsUnit v ∧ tail b w (1+w^(b-2)*N) c = w^(4*b-2)*N*v := by
  have u := correction_unit (nil_small ⟨_,hw⟩) (by omega) h₂ hc
  obtain ⟨v,hv,he⟩ := echo hn w hu
  refine ⟨_,u.mul hv,?_⟩
  rw [tail,last_reduction hw hc,he,show 4*b-2=3*b+(b-2) by omega,pow_add]
  ring

def readout (f : K →+* R) (q : ℕ → K) (b : ℕ) (w S : R) :=
  tail b w S (testpol f q b (phase (w*S)))

theorem at_width (hb : 2≤b) (h₂ : IsUnit (2:R)) (hu : IsUnit (b:R)) (f : K →+* R) :
    ∃ q : ℕ → K, ∀ w : R, w^(4*b)=0 →
      readout f q b w 1=0 ∧ ∀ N, IsNilpotent N →
        ∃ v, IsUnit v ∧ readout f q b w (1+w^(b-2)*N)= w^(4*b-2)*N*v := by
  obtain ⟨q,hq⟩ := universal b f
  refine ⟨q,fun w hw => ⟨?_,?_⟩⟩
  · obtain ⟨d,hd⟩ := hq (w*1)
    rw [readout,tail,last_reduction hw hd,one_pow,sub_self,mul_zero]
  · intro N hn
    obtain ⟨d,hd⟩ := hq (w*(1+w^(b-2)*N))
    exact signal hb h₂ hu hw hn hd

end BlockTrace
