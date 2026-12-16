import Primeros
import Lo19Baa6Close
import Lo19Bab6Close
import Lo19Bb6Close

open Finset Erdos1020Proof
namespace Three.Low
set_option maxHeartbeats 2600000

theorem point19 {F : Family 19} (G : Game F 6) (W : Far F 6) : F.card < 14295 := by
  have hw : score F ⟨1978017850870410525150005827211264,1978017850870410525154403873722368⟩ = 2^19 := supply G W (by rfl) (by decide +kernel)
  rcases score_one F 1978017850870410525149936016949248 with hx|hx
  · exact Lo19.Lo19Bb6.solve G hw hx
  rcases score_one F 1978017850870410506563651840770048 with hy|hy
  · exact Lo19.Lo19Bab6.solve G hx hy
  · exact Lo19.Lo19Baa6.solve G hy
#print axioms point19
end Three.Low
