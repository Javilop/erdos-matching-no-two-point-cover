import Primeros
import Lo22Baa7Close
import Lo22Bab7Close
import Lo22Bb7Close

open Finset Erdos1020Proof
namespace Three.Low
set_option maxHeartbeats 2600000

theorem point22 {F : Family 22} (G : Game F 7) (W : Far F 7) : F.card < 91309 := by
  have hw : score F ⟨604946430081668379490443460531613863936,604946430081668379490443742006590574592⟩ = 2^22 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 604946430081668379490443456063757090816 with hx|hx
  · exact Lo22.Lo22Bb7.solve G hw hx
  rcases score_one F 604946430081668379489253933876464582656 with hy|hy
  · exact Lo22.Lo22Bab7.solve G hx hy
  · exact Lo22.Lo22Baa7.solve G hy
#print axioms point22
end Three.Low
