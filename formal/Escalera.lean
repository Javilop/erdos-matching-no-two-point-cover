import Herencia

open Finset Erdos1020Proof
namespace Three
variable {n r k : ℕ}

def Penalty (n r d : ℕ) : Prop :=
  ∀ F : Family n, Game F r → Far F r → F.card + (n-d).choose (r-1) ≤ star n r

def LowerTable : Prop := ∀ j, 2 ≤ j → j ≤ 8 → Penalty 25 j 10

lemma extra_binom {a b k : ℕ} (hk : k+1 ≤ a) (lt : a < b) :
    a.choose (k+1) < b.choose (k+1) := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose _ lt)
  rw [Nat.choose_succ_succ']
  have h := Nat.choose_pos (show k ≤ a by omega)
  omega

/-- Enough cost to add one row of Pascal's triangle, including the case
where the link consists of double-star sets only. -/
lemma next_penalty {d : ℕ} (dn : d ≤ n) (siz : k+2+2 ≤ d)
    (room : k+2+3 ≤ n) (cap : 3*(k+2) ≤ n+1)
    (base : Penalty n (k+2) d)
    (link : ∀ F : Family n, Game F (k+1) → (outs F).Nonempty →
     F.card + (n-d).choose k ≤ star n (k+1)) :
    Penalty (n+1) (k+2) d := by
  intro F G outside
  obtain ⟨G0,G1⟩ := games G (by omega) cap
  have far := G.far_deletion room outside
  have c := base _ G0 far
  have up : (part F true).card + (n-d).choose k ≤ star n (k+1) := by
    by_cases h : (outs (part F true)).Nonempty
    · exact link _ G1 h
    · obtain ⟨A,hA,_⟩ := far
      exact le_trans (Nat.add_le_add_left (Nat.choose_le_choose k (show n-d ≤ n-(k+2)-2 by omega)) _)
        (G.link_cost cap ⟨A,hA⟩ h)
  have size := split_card F
  change F.card + (n+1-d).choose (k+1) ≤ star (n+1) (k+1+1)
  change (part F false).card + (n-d).choose (k+1) ≤ star n (k+1+1) at c
  rw [show n+1-d=n-d+1 by omega,Nat.choose_succ_succ',star_pascal (by omega)]
  omega

lemma lift_eight (init : LowerTable) (hn : 25 ≤ n) :
    ∀ j, 2 ≤ j → j ≤ 8 → Penalty n j 10 := by
  induction n, hn using Nat.le_induction with
  | base => exact init
  | succ n hn ih =>
    intro j h2 h8
    obtain ⟨k,rfl⟩ : ∃ k, j = k + 2 := ⟨j-2,by omega⟩
    refine next_penalty (by omega) (by omega) (by omega) (by omega) (ih _ h2 h8) ?_
    intro F G ho
    cases k with
    | zero => exact (no_one G ho).elim
    | succ k =>
      by_cases h : Far F (k+1+1)
      · exact ih (k+1+1) (by omega) (by omega) _ G h
      · have val := outsider_one G (by omega) ho h
        have gain := extra_binom (a:=n-10) (b:=n-(k+1+1)-2) (k:=k) (by omega) (by omega)
        omega

lemma eight_nonstrict (init : LowerTable) (hn : 25 ≤ n)
    (F : Family n) (G : Game F 8) (ho : (outs F).Nonempty) :
    F.card + (n-10).choose 7 ≤ star n 8 + 1 := by
  by_cases h : Far F 8
  · have eq := lift_eight init hn 8 (by decide) le_rfl _ G h
    exact eq.trans (by omega)
  · have v := outsider_one (k:=7) G (by omega) ho h
    rwa [show n-(7+1)-2 = n-10 by omega] at v

lemma lift_nine (init : LowerTable) (p9 : Penalty 28 9 11) (hn : 28 ≤ n) :
    Penalty n 9 11 := by
  induction n, hn using Nat.le_induction with
  | base => exact p9
  | succ n hn ih =>
    refine next_penalty (k:=7) (by omega) (by omega) (by omega) (by omega) ih ?_
    intro F G ho
    have val := eight_nonstrict init (by omega) F G ho
    have gain := extra_binom (a:=n-11) (b:=n-10) (k:=6) (by omega) (by omega)
    change (n-11).choose 7 < (n-10).choose 7 at gain
    change F.card + (n-11).choose 7 ≤ star n 8
    omega

lemma nine_nonstrict (init : LowerTable) (p9 : Penalty 28 9 11) (hn : 28 ≤ n)
    (F : Family n) (G : Game F 9) (ho : (outs F).Nonempty) :
    F.card + (n-11).choose 8 ≤ star n 9 + 1 := by
  by_cases h : Far F 9
  · have eq := lift_nine init p9 hn _ G h
    exact eq.trans (by omega)
  · have v := outsider_one (k:=8) G (by omega) ho h
    rwa [show n-(8+1)-2 = n-11 by omega] at v

#print axioms lift_eight
#print axioms lift_nine
end Three
