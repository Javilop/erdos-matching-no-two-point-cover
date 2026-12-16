import Bloqueo

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


variable {F : Family n} {E : Edge n}

lemma occ_cap (a : Edge n) (t : ℕ) : occ a t ≤ a.card :=
  card_le_card (filter_subset _ _)

lemma pack3 (a : Fin 2 → Edge n) (first : ∀ i, Disjoint E (a i))
    (rest : ∀ i j, i ≠ j → Disjoint (a i) (a j)) :
    ∀ i j : Fin 3, i ≠ j → Disjoint ((Fin.cons E a : Fin 3 → Edge n) i) ((Fin.cons E a : Fin 3 → Edge n) j) := by
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact fun ne => (ne rfl).elim
    | succ y => intro _; simpa using first y
  | succ x =>
    induction j using Fin.cases with
    | zero => intro _; simpa using (first x).symm
    | succ y =>
      intro ne
      simpa using rest x y (fun h => ne (by rw [h]))

lemma no_small_cuts (G : Game F r) (A : Fin 3 → Edge n) (hA : ∀ i, A i ∈ F)
    (dis : ∀ t < 3*r, t ≤ n → ∀ i j, i ≠ j → Disjoint (cut (A i) t) (cut (A j) t)) :
    False := by
  apply G.free
  apply schedule G.sh G.pos G.uniform A hA
  intro t ht
  by_cases sm : t < 3*r
  · have d : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun i => cut (A i) t) := fun i _ j _ => dis t sm ht i j
    unfold occ
    rw [← card_biUnion d]
    refine le_trans (card_le_card ?_) (segment_count ht).le
    intro x h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact segment_mem.mpr (mem_filter.mp hi).2
  · calc
      _ ≤ ∑ _ : Fin 3, r := by
        apply sum_le_sum
        exact fun i _ => (occ_cap _ _).trans (G.uniform _ (hA i)).le
      _ = 3*r := by simp
      _ ≤ _ := le_of_not_gt sm

lemma Game.blocks (G : Game F r) (he : E ∈ F) : Blocks F E := by
  intro a d ds ha
  apply no_small_cuts G (Fin.cons E a)
  · intro i
    induction i using Fin.cases with
    | zero => simpa using he
    | succ x => simpa using ha x
  · intro t _ _ i j ne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (pack3 a d ds i j ne)

lemma Game.blocks_link {H : Family (n+1)} (G : Game H r) (cap : 3*r ≤ n+1)
    (he : E ∈ part H false) : Blocks (part H true) E := by
  intro a d ds ha
  let v : Fin 3 → Edge n := Fin.cons E a
  let f : Fin 3 → Bool := Fin.cons false fun _ : Fin 2 => true
  apply no_small_cuts G (fun i => lifted (f i) (v i))
  · intro i
    induction i using Fin.cases with
    | zero => simpa [f,v] using mem_part.mp he
    | succ x => simpa [f,v] using mem_part.mp (ha x)
  · intro t sm _ i j ne
    have low (i : Fin 3) : cut (lifted (f i) (v i)) t ⊆ (v i).map Fin.castSuccEmb := by
      intro b hb
      obtain ⟨hm,ht⟩ := mem_filter.mp hb
      have ne : b ≠ Fin.last n := fun h => by
        rw [h] at ht
        change n < t at ht
        omega
      unfold lifted at hm
      split at hm
      · exact (mem_insert.mp hm).resolve_left ne
      · exact hm
    exact Disjoint.mono (low i) (low j)
      ((disjoint_map Fin.castSuccEmb).mpr (pack3 a d ds i j ne))

end Three
