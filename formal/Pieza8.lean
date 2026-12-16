import Bb8Close
import Bab8Close
import Baa8Close
import Primeros

open Finset Erdos1020Proof
namespace Three
set_option maxHeartbeats 1300000
theorem edge8 {F : Family 25} (G : Game F 8) (W : Far F 8) :
    F.card + Nat.choose 15 7 ≤ star 25 8 := by
  have hw : score F ⟨181237802248375857912163297689567518152724480,181237802248375857912163297707581916662206464⟩ = 2^25 :=
    supply G W (by rfl) (by decide +kernel)
  have hh : F.card < 584827 := by
    rcases score_one F 181237802248375857912163297689281575319240704 with hx|hx
    · exact Grid8.Bb8.solve G hw hx
    rcases score_one F 181237802248375857912163221559861588581679104 with hy|hy
    · exact Grid8.Bab8.solve G hx hy
    · exact Grid8.Baa8.solve G hy
  have e : 584827 + Nat.choose 15 7 = star 25 8 + 1 := by decide +kernel
  omega
#print axioms edge8
end Three
