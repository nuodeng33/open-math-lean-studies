import ParityNeutralCertTiled
import ParityHeaderArithmetic

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096

def CompleteNeutralTable : Prop :=
  ∀ {s p c n}, Candidate s p c n → n<827 ∧ ∃ table : List NeutralStrip, TableCert s p c n table

theorem off_top_exclusion_from_checked_table (cover : CompleteNeutralTable)
    {U : Hidden} {t : Site} (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) (hOff : c t≠L)
    (hTop : ∃ j : Site, c j=L ∧ 0<g U j) (hProbe : 0<gate U (probe L)) :
    ¬ (normal (insert t (live L U)) t=0 ∨
        size (gradient0 (live L U))=size (gradient0 (insert t (live L U)))) := by
  intro hz
  obtain ⟨s,n,hn,hn',hor,htop,hw⟩ := actual_header_window ht huniq hOff hTop hProbe
  obtain ⟨hD,hB,hAbs⟩ := off_top_arithmetic
    (show t ∉ live L U by rw [mem_live,ht]; exact lt_irrefl _) hOff hz s n htop
  have hc := (encoded t).2.1
  have hc' : c t≤826 := by
    have h₁ := (encoded t).2.2.1
    unfold L at h₁ hOff
    omega
  have hp : p t≤827 := (encoded t).1
  have hg : n<827 → lower s (p t) (c t) n < upper s (p t) (c t) n := by
    intro hlt
    exact_mod_cast (hw hlt).1.trans (hw hlt).2
  have hC : Candidate s (p t) (c t) n :=
    ⟨hn,hn',hc,hc',hp,(encoded t).2.2.2.1,hD,hB,hg⟩
  obtain ⟨hlt,T,hT⟩ := cover hC
  obtain ⟨hl,hu⟩ := physical_table_bounds ht (denom_pos hc hc') hor (hw hlt).1 (hw hlt).2 hT
  have hRange := abs_le.mp hAbs
  rcases hT.sep with hl'|hu'
  · exact (not_lt_of_ge hRange.2) (hl'.trans_le
      (add_le_add_left (mul_le_mul_of_nonneg_left hl (by norm_num)) _))
  · exact (not_lt_of_ge hRange.1) ((add_le_add_left
      (mul_le_mul_of_nonneg_left hu (by norm_num)) _).trans_lt hu')

theorem visible_no_equal_norm_from_checked_table (cover : CompleteNeutralTable)
    {η : ℝ} {S : State} {U : Hidden} {t : Site} (hv : VisibleEnd η S U) (hE : energy (unpack S)≤47/η)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) :
    size (gradient0 (live L U))≠size (gradient0 (insert t (live L U))) := by
  intro h
  have htop := hv.2.2.2.2.2.2.2.2 hE
  have hoff := equal_size_not_top ht huniq htop h
  exact off_top_exclusion_from_checked_table cover ht huniq hoff htop hv.2.2.2.2.1 (.inr h)

theorem visible_no_active_zero_from_checked_table (cover : CompleteNeutralTable)
    {η : ℝ} {S : State} {U : Hidden} {t : Site} (hv : VisibleEnd η S U) (hE : energy (unpack S)≤47/η)
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) :
    normal (insert t (live L U)) t≠0 := by
  intro h
  have htop := hv.2.2.2.2.2.2.2.2 hE
  have hoff : c t≠L := fun hc => visible_top_active_normal_ne_zero hv hE ht huniq hc h
  exact off_top_exclusion_from_checked_table cover ht huniq hoff htop hv.2.2.2.2.1 (.inl h)

#print axioms off_top_exclusion_from_checked_table
#print axioms visible_no_equal_norm_from_checked_table
#print axioms visible_no_active_zero_from_checked_table
end MAIS.CoinLine.Parity.SingleTail.Neutral
