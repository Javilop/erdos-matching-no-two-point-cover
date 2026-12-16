import Dividir

open Finset Erdos1020Proof
namespace Three
variable {n r m : ℕ} {p q : Cell} {F : Family n} {j : ℕ}

lemma Cell.sameSet {u v : Bits}
    (h : ∀ i < n, p.val u (i+1) = q.val v (i+1)) :
    p.points n u = q.points n v := by
  ext i
  have l : p.val u i.val = q.val v i.val := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)
  simp only [Cell.points,mem_filter,h i.val i.isLt,l]

lemma half_scores (F : Family n) (V : p.Valid n r m) (hr : r ≤ 10)
    (H : Cell.splits n p j = true) :
    score F (p.upper j) + score F (p.lower j) = 2*score F p := by
  obtain ⟨hj,_,_,U,L⟩ := Cell.halves V hr H
  have aux1 (u v : Bits) (inV : j ∈ v) (eq : ∀ i ≠ j, i ∈ u ↔ i ∈ v) :
      (p.upper j).points n u = p.points n v := by
    apply Cell.sameSet
    intro i hi
    simp only [Cell.val, U i hi]
    by_cases h : i = j
    · subst i
      simp [inV,Cell.upper]
    · simp [eq i h,h, Cell.upper]
  have aux2 (u v : Bits) (inV : j ∉ v) (eq : ∀ i ≠ j, i ∈ u ↔ i ∈ v) :
      (p.lower j).points n u = p.points n v := by
    apply Cell.sameSet
    intro i hi
    simp only [Cell.val, L i hi]
    by_cases h : i = j
    · subst i
      simp [inV,Cell.lower]
    · simp [eq i h,h, Cell.lower]
  have Sw := swap_sum (range n) {j} (by simpa using hj) (fun u => bit F (p.points n u))
  rw [two_mul]
  unfold score allBits
  conv => rhs; rhs; rw [← Sw]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have E (i : ℕ) (hi : i ≠ j) : i ∈ u ↔ i ∈ symmDiff u ({j} : Bits) := by
    simp [mem_symmDiff,hi]
  by_cases hu : j ∈ u
  · rw [aux1 u u hu (fun _ _ => Iff.rfl),aux2 u _ (by simp [mem_symmDiff,hu]) E]
  · rw [aux2 u u hu (fun _ _ => Iff.rfl),aux1 u _ (by simp [mem_symmDiff,hu]) E, add_comm]

end Three
