import Bb9Close
import Bab9Close
import Baa9Close
import Primeros

open Finset Erdos1020Proof
namespace Three
set_option maxHeartbeats 1300000
theorem edge9 {F : Family 28} (G : Game F 9) (W : Far F 9) :
    F.card + Nat.choose 17 8 ≤ star 28 9 := by
  have hw : score F ⟨53449202736673021008591902453622893206517974568960,53449202736673021008591902453624046128022581415936⟩ = 2^28 :=
    supply G W (by rfl) (by decide +kernel)
  have hh : F.card < 3758041 := by
    rcases score_one F 53449202736673021008591902453622874906176631603200 with hx|hx
    · exact Grid9.Bb9.solve G hw hx
    rcases score_one F 53449202736673021008591902448750592027025427660800 with hy|hy
    · exact Grid9.Bab9.solve G hx hy
    · exact Grid9.Baa9.solve G hy
  have e : 3758041 + Nat.choose 17 8 = star 28 9 + 1 := by decide +kernel
  omega
#print axioms edge9
end Three
