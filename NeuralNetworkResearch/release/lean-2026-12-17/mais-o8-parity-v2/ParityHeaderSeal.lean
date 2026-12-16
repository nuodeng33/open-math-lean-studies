import ParityHeaderRows
import ParityHeaderInverse
import ParityHeaderArithmetic
/-! Final finite certificate over all off-top integer headers, for the
entire closed target window. No parity restriction on the candidate. -/
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

theorem candidate_certificate {s : Bool} {p c n : ℕ} (H : Candidate s p c n) :
    n<827 ∧ ∃ table : List NeutralStrip, TableCert s p c n table := by
  have hr : rows test s 1 827 = true := by cases s;exact rows_false;exact rows_true
  have hn : n ∈ List.range' 1 827 :=
    (Length827Grid.interval ..).mpr (by have h := H.hn; have h' := H.hn';omega)
  exact table_ok H (H.checked (List.all_eq_true.mp hr n hn))

#print axioms candidate_certificate

end MAIS.CoinLine.Parity.SingleTail.Neutral
