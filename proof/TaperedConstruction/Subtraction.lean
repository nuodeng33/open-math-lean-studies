module

public import TaperedConstruction.Series

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι : Type*} {r k n w d u : ℕ} {V W : Bank ι} {P Q : Formal ι}

theorem Usable.product (p : Usable V d P) (q : Usable V u Q) (h : d+u ≤ r) :
    ∃ W, Build r V 1 W ∧ Usable W (d+u) (P*Q) := by
  have hd := (natDegree_mul_le ..).trans (Nat.add_le_add p.degree q.degree)
  exact ⟨_,.gate p.mem q.mem (hd.trans h),new_mem _ _,hd⟩

theorem Base.series_ready (h : Base V) (hr : r ≤ 2^k)
    (hm : 0<n) (hn : n*(w+1) ≤ r) :
    ∃ W, Build r V (9*k) W ∧ Usable W (n*(w+1)) (fixed (series w n 1)) ∧
      Usable W (n*(w+1)) (fixed (series w n 2)) := by
  have hw : w+1 ≤ r := (Nat.le_mul_of_pos_left _ hm).trans hn
  have hk : n ≤ 2^k := (Nat.le_mul_of_pos_right _ (Nat.succ_pos w)).trans (hn.trans hr)
  obtain ⟨U,hu,hx⟩ := h.power hw hr
  have aux (W : Bank ι) (hW : U ≤ W) (c : ℝ) :
      ∃ Z, Build r W (3*k) Z ∧ Usable Z (n*(w+1)) (fixed (series w n c)) := by
    have hp := W.smul_mem (MvPolynomial.C c : Weights ι) (hW hx)
    obtain ⟨Z,hz,_,hg⟩ := fast (hW (hu.include h.one)) hp hk (r := r)
      ((Nat.mul_le_mul_left _ ((natDegree_smul_le _ _).trans (natDegree_X_pow _).le)).trans hn)
    exact ⟨Z,hz,by rw [fixed_series]; exact hg,natDegree_map_le.trans (series_degree w n c)⟩
  obtain ⟨W,hw',h₁⟩ := aux U le_rfl 1
  obtain ⟨Z,hz,h₂⟩ := aux W hw'.include 2
  exact ⟨Z,.merge (hu.then_do hw') hz (by omega), h₁.transport hz.include,h₂⟩

namespace Widths
variable {p : Widths} {s t a : ℕ}

theorem Ready.restrict (h : p.Ready s V) (ht : t ≤ s) : p.Ready t V :=
  ⟨h.initial,fun j hj => h.first j (hj.trans_le ht),fun j hj => h.second j (hj.trans_le ht),
    fun j hj => h.both j (hj.trans_le ht),fun j hj => h.diag j (hj.trans_le ht)⟩

theorem Ready.base_block (h : p.Ready t V) (base : Base V) (hr : r ≤ 2^k)
    (ha : X^a ∈ V) (hm : 0<n) (hs : a + (n*(w+1)+p.cap t) ≤ r) :
    ∃ W, Build r V (2*t+9*k+3) W ∧
      Usable W (a + (n*(w+1)+p.cap t)) (fixed (p.baseBlock t a w n)) := by
  obtain ⟨U,hu,hi,hj⟩ := h.references (show p.cap t ≤ r by omega)
  obtain ⟨W,hw,h₁,h₂⟩ := (base.transport hu.include).series_ready hr hm
    (show n*(w+1) ≤ r by omega)
  have h₀ : n*(w+1)+p.cap t ≤ r := by omega
  obtain ⟨Z,hz,hP⟩ := h₁.product (hi.transport hw.include) h₀
  obtain ⟨T,ht,hQ⟩ := (h₂.transport hz.include).product
    (hj.transport (hw.include.trans hz.include)) h₀
  have he := (hP.transport ht.include).add (hQ.smul (MvPolynomial.C ((2:ℝ)^a)))
  have hx : Usable T a (X^a) :=
    ⟨ht.include (hz.include (hw.include (hu.include ha))), (natDegree_X_pow _).le⟩
  obtain ⟨Y,hy,hY⟩ := hx.product he hs
  refine ⟨Y,.merge (((hu.then_do hw).then_do hz).then_do ht) hy (by omega),?_⟩
  rw [baseBlock,fixed_mul,fixed_power,fixed_add,fixed_smul,fixed_mul,fixed_mul]
  exact hY

end Widths
end
end MultiplicationBudget.TaperedConstruction
