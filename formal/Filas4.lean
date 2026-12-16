import Orientar

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

variable {F : Family n} {m : ℕ} {a b c d : Draw}

def test2 (n t : ℕ) (a b : Draw) : Bool :=
  if Nat.beq t 1 then fit n 1 a b b else fit n 1 a a b

def isZero (n : ℕ) (p : Cell) :=
  fit n 1 ⟨p,0⟩ ⟨p,0⟩ ⟨p,0⟩

lemma Game.zero (G : Game F r) {p : Cell} (hp : p.Valid n r m)
    (e : isZero n p = true) : score F p = 0 := by
  let z : Draw := ⟨p,0⟩
  have H := G.excludes (a:=z) (b:=z) (c:=z) hp hp hp e
  change score F z.p = _
  rw [← z.scale]
  apply sum_eq_zero
  intro u _
  exact if_neg fun a => H u a a a

lemma Game.two (G : Game F r) {t : ℕ} (ha : a.p.Valid n r m) (hb : b.p.Valid n r m)
    (e : test2 n t a b = true) : score F a.p + score F b.p ≤ 2^n := by
  have h (u : Bits) : a.take n u ∈ F → b.take n u ∈ F → False := by
    intro ia ib
    unfold test2 at e
    split at e
    · exact G.excludes ha hb hb e u ia ib ib
    · exact G.excludes ha ha hb e u ia ia ib
  rw [← a.scale, ← b.scale,← sum_add_distrib, ← all_card n]
  apply le_trans (sum_le_card_nsmul _ _ 1 ?_)
  · simp
  intro i _
  specialize h i
  simp only [Draw.count,bit]
  split <;> split <;> first | decide | contradiction | exact (h (by assumption) (by assumption)).elim

lemma Game.three (G : Game F r) (ha : a.p.Valid n r m) (hb : b.p.Valid n r m)
    (hc : c.p.Valid n r m) (e : fit n 1 a b c = true) :
    score F a.p + score F b.p + score F c.p ≤ 2 * 2^n := by
  rw [← a.scale, ← b.scale,← c.scale, ← sum_add_distrib, ← sum_add_distrib]
  apply le_trans (sum_le_card_nsmul _ _ 2 ?_)
  · simp [Nat.mul_comm]
  intro i _
  have h := G.excludes ha hb hc e i
  simp only [Draw.count,bit]
  split <;> split <;> split <;> first | decide | exact (h (by assumption) (by assumption) (by assumption)).elim

end Three
