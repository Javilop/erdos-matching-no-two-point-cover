import DirectHM
import Point19
import Pieza8
import Pieza9
import DiagonalLink
import EMC.HMThreshold
open Finset Erdos1020Proof
namespace Three.FK
open Three.Low
variable {n r : ℕ}

theorem diagonal : DiagonalAfterNine := by
  apply transport
  intro n k i j J hn hk hi hj hs hu h ht
  exact EMC.HM.threshold hn hk hi hj hs hu h ht

theorem sufficient (p : Step 22 7) : Anchors := by
  intro r hr
  by_cases large : 10 ≤ r
  · have s : start r = 3*r+1 := by unfold start;split_ifs <;> omega
    rw [s]
    intro F G W
    exact (diagonal r large F G W).trans (Nat.le_add_right _ _)
  interval_cases r
  · exact seed2 point8
  · exact seed3 point12
  · exact seed4 point15
  · exact seed5 point17
  · exact seed6 point19
  · exact p
  · intro F G W
    exact (edge8 G W).trans (Nat.le_add_right _ _)
  · intro F G W
    exact (edge9 G W).trans (Nat.le_add_right _ _)

#print axioms diagonal
#print axioms sufficient
end Three.FK
