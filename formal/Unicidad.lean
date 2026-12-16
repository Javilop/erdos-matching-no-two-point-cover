import Exteriores
import CasosHM
import Borde

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}
variable {L E A B C D S U X Y P Q : Edge n} {c i j x y : Fin n} {p : Edge n → Prop}

/-- Characterization at the nontrivial maximum.  Both directions include
the matching condition and the cover restriction. -/
theorem classify (hr : 4 ≤ k+1) (hn : 3*(k+1)+1 ≤ n)
    (u : Penalty n (k+1) (k+1+2)) (v : NontrivialValue n (k+1) (hmBound n (k+1)))
    (F : Family n) :
    (Legal F (k+1) ∧ LargeCover F ∧ F.card = hmBound n (k+1)) ↔
      Mixed F (k+1) := by
  constructor
  · rintro ⟨L,C,eq⟩
    refine transfer_equality (P:=fun H => Mixed H (k+1)) (by omega) (by omega) v
      (fun _ σ h => h.restore σ) (Mixed.linked hr hn) ?_ L C eq.ge
    intro G g go h
    exact shifted_hm (by omega) hn u g go h
  · rintro ⟨L,c,E,se,rfl⟩
    refine ⟨se.legal,se.cover (by omega),?_⟩
    have := se.count
    unfold hmBound
    rw [Nat.add_sub_cancel]
    omega

theorem classify8 (init : LowerTable) (hn : 25 ≤ n) (F : Family n) :
    (Legal F 8 ∧ LargeCover F ∧ F.card = hmBound n 8) ↔ Mixed F 8 :=
  classify (k:=7) (by decide) hn (lift_eight init hn 8 (by decide) (by decide))
    (eight_exact init hn) F

theorem classify9 (init : LowerTable) (p9 : Penalty 28 9 11) (hn : 28 ≤ n) (F : Family n) :
    (Legal F 9 ∧ LargeCover F ∧ F.card = hmBound n 9) ↔ Mixed F 9 :=
  classify (k:=8) (by decide) hn (lift_nine init p9 hn) (nine_exact init p9 hn) F

theorem boundary_models (hr : 0 < r) (hn : 3*r = n) (F : Family n) (L : Legal F r) :
    F.card = (n-1).choose r ↔ ∃ U : Edge n, U.card = n-1 ∧ F = U.powersetCard r := by
  constructor
  · exact boundary_clique hr hn L
  · rintro ⟨U,h,rfl⟩
    rw [card_powersetCard,h]

#print axioms classify
#print axioms classify8
#print axioms classify9
#print axioms boundary_models

end Three
