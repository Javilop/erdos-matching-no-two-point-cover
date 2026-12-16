import Paralelo

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

namespace Packed

variable {m i : ℕ} {a b c d : Draw} {p q : Cell}

lemma small (V : p.Valid n r m) (hi : i < n) :
    dig p.lo i ≤ dig p.hi i ∧ dig p.hi i ≤ dig p.lo i + 1 ∧ dig p.hi i ≤ r := by
  obtain ⟨hl,hh,hu,_⟩ := V.step i hi
  have old := V.bounds ∅ i hi.le
  let U := Finset.range n
  have sub : occ (p.points n U) (i+1) ≤ r := by
    rw [← V.size U]
    exact card_filter_le _ _
  rw [V.occ_eq U (i+1) hi] at sub
  have h : dig p.hi i ≤ r := by simpa [U,Cell.val,hi] using sub
  exact ⟨hh,hu.trans (Nat.add_le_add_right ((old.1.trans old.2).trans hl) _),h⟩

def orient (x : Draw) : Draw := ⟨x.p,(x.p.hi-x.p.lo) &&& x.flags⟩
def firstWord (x : Draw) := x.p.lo + (orient x).flags
def secondWord (x : Draw) := x.p.hi - (orient x).flags

lemma across (V : a.p.Valid n r m) (L : a.p.lo ≤ a.p.hi) (hi : i < n) :
    dig (orient a).flags i ≤ dig a.p.hi i - dig a.p.lo i := by
  unfold orient
  rw [dig_and,dig_sub (n:=n) L (fun k hk => (small V hk).1) hi]
  exact Nat.and_le_left

lemma digit_lt (x i : ℕ) : dig x i < 64 := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ i ih => exact ih (x / 64)

lemma bounds_word (V : a.p.Valid n r m) (L : a.p.lo ≤ a.p.hi) (hi : i < n) :
    dig (firstWord a) i = (orient a).left i ∧ dig (secondWord a) i = (orient a).right i ∧
    dig (firstWord a) i ≤ r ∧ dig (secondWord a) i ≤ r := by
  have cap (k : ℕ) (hk : k < n) : dig a.p.lo k + dig (orient a).flags k < 64 := by
    have := across V L hk
    have h := (small V hk).1
    have low := digit_lt a.p.hi k
    omega
  have sub (k : ℕ) (hk : k<n) : dig (orient a).flags k ≤ dig a.p.hi k :=
    (across V L hk).trans (Nat.sub_le _ _)
  have old : (orient a).flags ≤ a.p.hi := Nat.and_le_left.trans (Nat.sub_le _ _)
  have H := small V hi
  have h := across V L hi
  unfold firstWord secondWord
  rw [dig_add cap hi,dig_sub old sub hi]
  simp only [Draw.left, Draw.right, show (orient a).p = a.p from rfl]
  split <;> omega

end Packed
end Three
