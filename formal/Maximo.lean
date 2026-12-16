import MaxHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

/-- The Erdős matching formula for prohibition of three disjoint edges.
Small n is included, with no truncation error at n < 3*r. -/
def erdos (n r : ℕ) :=
  if n < 3*r then n.choose r else
  max ((3*r-1).choose r) (n.choose r - (n-2).choose r)

lemma exact_formula (hr : 0 < r)
    (level : ∀ n ≥ 3*r+1, Claim n r (star n r)) (n : ℕ) :
    Sharp n r (erdos n r) := by
  unfold erdos
  split
  · next lt => exact small lt
  · next ge =>
    have hn : 2 ≤ n := by omega
    change Sharp n r (max ((3*r-1).choose r) (star n r))
    by_cases h : 3*r = n
    · have h0 := kleitman hr h
      obtain ⟨F,u,f,b⟩ := lowerStar hn r
      have le : star n r ≤ (3*r-1).choose r := by
        rw [← b, h]
        exact h0.1 F u f
      rw [max_eq_left le, h]
      exact h0
    · have h0 := level n (by omega)
      obtain ⟨F,u,f,b⟩ := lowerClique (n := n) (r := r) (3*r-1) (by omega) (by omega)
      have le : (3*r-1).choose r ≤ star n r := by
        rw [← b]
        exact h0 F u f
      rw [max_eq_right le]
      exact ⟨h0,lowerStar hn r⟩


end Three
