import Unicidad
open Finset Erdos1020Proof
namespace Three

def DiagonalAfterNine : Prop := ∀ r, 10 ≤ r → Penalty (3*r+1) r (r+2)

theorem propagate_nine (p : Penalty 28 9 11) (init : LowerTable)
    (diag : DiagonalAfterNine) (r : ℕ) (hr : 9 ≤ r) :
    ∀ n : ℕ, 3*r+1 ≤ n → Penalty n r (r+2) := by
  induction r, hr using Nat.le_induction with
  | base => exact fun _ h => lift_nine init p h
  | succ r hr ih =>
    obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact diag _ (by omega)
    | succ n hn prev =>
      refine next_penalty (k:=k) (by omega) (by omega) (by omega) (by omega) prev ?_
      intro F G ho
      have hh : F.card + (n-(k+1+2)).choose k ≤ star n (k+1) + 1 := by
        by_cases h : Far F (k+1)
        · exact le_trans (ih n (by omega) F G h) (by omega)
        · have hv := outsider_one (k:=k) G (by omega) ho h
          rwa [show n-(k+1)-2 = n-(k+1+2) by omega] at hv
      obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1, by omega⟩
      have gain := extra_binom (a:=n-(l+1+1+1+2)) (b:=n-(l+1+1+2)) (k:=l) (by omega) (by omega)
      omega

theorem upper_from_penalty {n r : ℕ} (hr : 9 ≤ r) (hn : 3*r+1 ≤ n)
    (p : Penalty n r (r+2)) : Strong n r := by
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
  intro F G ho
  by_cases h : Far F (k+1)
  · exact (p F G h).trans (by omega)
  · have hv := outsider_one (k:=k) G (by omega) ho h
    simpa only [Nat.add_sub_cancel, show n-(k+1)-2 = n-(k+1+2) by omega] using hv

theorem all_larger (p : Penalty 28 9 11) (init : LowerTable)
    (diag : DiagonalAfterNine) {n r : ℕ} (hr : 9 ≤ r) (hn : 3*r+1 ≤ n) :
    NontrivialValue n r (hmBound n r) ∧
    ∀ F : Family n, (Legal F r ∧ LargeCover F ∧ F.card = hmBound n r) ↔ Mixed F r := by
  have pen := propagate_nine p init diag r hr n hn
  have st := upper_from_penalty hr hn pen
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
  have value := exact_hm (k:=k) (by omega) (by omega) st
  exact ⟨value, classify (by omega) hn pen value⟩

#print axioms propagate_nine
#print axioms all_larger
end Three
