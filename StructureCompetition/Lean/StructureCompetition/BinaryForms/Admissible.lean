module

public import StructureCompetition.BinaryForms.Frequencies

/-! Allowed pairs and the surviving Fourier frequencies of a signed grid. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k j : ℕ} {e : ℝ} {a : ℝ}

def Admissible (d k : ℕ) (e : ℝ) :=
  3≤k ∧ ((e=1 ∧ Even d ∧ 2*k≤d) ∨ (e= -1 ∧ k≤d ∧ Even (d-k)))

theorem Admissible.grid_pos (h : Admissible d k e) : 0<k := by have := h.1;omega

theorem Admissible.degree (h : Admissible d k e) : k≤d :=
  h.2.elim (fun ha => by have := ha.2.2;omega) (fun ha => ha.2.1)

theorem Admissible.abs (h : Admissible d k e) : |e|=1 := by
  rcases h.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem Admissible.power (h : Admissible d k e) : e^k=(-1:ℝ)^d := by
  rcases h.2 with ⟨rfl,hd,_⟩|⟨rfl,hk,he⟩
  · rw [one_pow,hd.neg_one_pow]
  conv_rhs => rw [←Nat.sub_add_cancel hk,pow_add,he.neg_one_pow,one_mul]

theorem Support.admissible {S : Finset ℝ} {P : ℝ[X]} {w : ℝ → ℝ}
    (h : Support d P S w) (hc : 3≤S.card) (hn : Nonconstant d P)
    (hp : Pattern d P S e) : Admissible d S.card e := by
  refine ⟨hc,?_⟩
  rcases eq_or_eq_neg_of_abs_eq hp.unit with rfl|rfl
  · have he := hp.even h
    refine .inl ⟨rfl,he,?_⟩
    obtain ⟨n,eq⟩ := he
    rw [←two_mul] at eq
    subst d
    obtain ⟨t,ht⟩ := h.nonempty
    exact (h.equal_signs hn (h.sign t ht) (fun x hx => hp.same x hx t ht)).1
  exact .inr ⟨rfl,h.size hn,hp.parity h hn⟩

open Classical in
def modes (d k : ℕ) (e : ℝ) :=
  (Finset.range (d+1)).filter (fun j => cis (mode d j*step k)=(e:ℂ))

theorem mem_modes : j∈modes d k e ↔ j≤d ∧ cis (mode d j*step k)=(e:ℂ) := by
  classical
  rw [modes,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem mode_zero (he : Even d) : ∃ j∈modes d k 1, mode d j=0 := by
  obtain ⟨n,rfl⟩ := he
  have hz : mode (n+n) n=0 := by unfold mode;push_cast;ring
  refine ⟨n,mem_modes.mpr ⟨by omega,?_⟩,hz⟩
  rw [hz,zero_mul,cis_zero,Complex.ofReal_one]

theorem mode_double (hk : 0<k) (he : Even d) (hd : 2*k≤d) :
    ∃ j∈modes d k 1, mode d j=2*k := by
  obtain ⟨n,rfl⟩ := he
  have hz : mode (n+n) (n-k)=2*k := by
    rw [mode,Nat.cast_add,Nat.cast_sub (by omega : k≤n)]
    ring
  refine ⟨n-k,mem_modes.mpr ⟨by omega,?_⟩,hz⟩
  rw [hz,mul_assoc,turns hk,two_mul,cis_add,cis_pi,Complex.ofReal_one]
  norm_num

theorem mode_basic (hk : 0<k) (hd : k≤d) (he : Even (d-k)) :
    ∃ j∈modes d k (-1), mode d j=k := by
  obtain ⟨n,hn⟩ := he
  have he' : d=k+(n+n) := by omega
  have hz : mode d n=k := by rw [mode,he'];push_cast;ring
  refine ⟨n,mem_modes.mpr ⟨by omega,?_⟩,hz⟩
  rw [hz,turns hk,cis_pi,Complex.ofReal_neg,Complex.ofReal_one]

theorem Admissible.nonempty (h : Admissible d k e) : (modes d k e).Nonempty := by
  rcases h.2 with ⟨rfl,he,_⟩|⟨rfl,hd,he⟩
  · obtain ⟨j,hj,_⟩ := mode_zero (k := k) he
    exact ⟨j,hj⟩
  obtain ⟨j,hj,_⟩ := mode_basic h.grid_pos hd he
  exact ⟨j,hj⟩

end
end StructureCompetition.BinaryForms
