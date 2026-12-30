import SmallCover.Witnesses

namespace SmallCover

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order20 : search 20 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order18 : search 18 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order16 : search 16 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order15 : search 15 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order14 : search 14 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order12 : search 12 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order10 : search 10 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order9 : search 9 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order8 : search 8 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order7 : search 7 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2048 in
theorem order5 : search 5 = true := by decide +kernel

def Selected (n : Nat) : Prop :=
  n = 20 ∨ n = 18 ∨ n = 16 ∨ n = 15 ∨ n = 14 ∨ n = 12 ∨ n = 10 ∨ n = 9 ∨ n = 8 ∨ n = 7 ∨ n = 5

theorem all_orders {n : Nat} (hn : Selected n) : search n = true := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order20
  · exact order18
  · exact order16
  · exact order15
  · exact order14
  · exact order12
  · exact order10
  · exact order9
  · exact order8
  · exact order7
  · exact order5

theorem live {n a b c : Nat} (hn : Selected n)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hv : valid (table n a b c) = true)
    (hs : active (profile (axis n) (table n a b c)) = true) :
    certified (table n a b c) = true :=
  certified_of_accept (accept_of_search (all_orders hn) ha hb hc) hv hs

end SmallCover
