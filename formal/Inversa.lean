import Variables

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {M F : Family n} {U A B C D : Edge n} {i j : Fin n}

lemma opposite_swap (ia : i ∈ A) (ja : j ∉ A) :
    A.map (Equiv.swap i j).toEmbedding = insert j (A.erase i) := by
  ext x
  rw [mem_map_equiv,Equiv.symm_swap,mem_insert,mem_erase]
  by_cases xi : x=i
  · subst x
    have ne : i ≠ j := fun h => ja (h ▸ ia)
    simp [ja,ne]
  by_cases xj : x=j
  · subst x;simp [ia]
  rw [Equiv.swap_apply_of_ne_of_ne xi xj]
  tauto

lemma other_swap (h : i ∈ A ↔ j ∈ A) :
    A.map (Equiv.swap i j).toEmbedding = A := by
  ext x
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases xi : x=i
  · subst x;simp [h]
  by_cases xj : x=j
  · subst x;simp [h]
  rw [Equiv.swap_apply_of_ne_of_ne xi xj]

lemma forced_in (L : Legal F r) (ne : i ≠ j) (e : rename (Equiv.swap i j) F ≠ shift i j F) :
    ∃ A, Variable (shift i j F) r i j A ∧ insert i A ∈ F := by
  obtain ⟨b,hb,no⟩ := not_subset.mp (show ¬ rename (Equiv.swap i j) F ⊆ shift i j F from
    fun t => e (eq_of_subset_of_card_le t (by rw [card_shift,rename_size])))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  have cmp := UV.compress_mem_compression (u := {i}) (v := {j}) ha
  change UV.compress ({i} : Edge n) {j} a ∈ shift i j F at cmp
  rw [compress_singleton_eq i j ne] at cmp
  split at cmp
  · next h =>
      rw [Equiv.swap_comm,opposite_swap h.1 h.2] at no
      exact (no cmp).elim
  · next neg =>
      have diff : ¬ (i ∈ a ↔ j ∈ a) := fun h => no (by rw [other_swap h];exact cmp)
      have ia : i ∈ a := by tauto
      have ja : j ∉ a := by tauto
      rw [opposite_swap ia ja] at no
      refine ⟨a.erase i,⟨(card_erase_add_one ia).trans (L.unif _ ha),
        notMem_erase _ _,fun h => ja (mem_of_mem_erase h),by rwa [insert_erase ia],no⟩,?_⟩
      rwa [insert_erase ia]

theorem Linked.reverse (L : Legal F r) (hr : 0 < r) (ne : i ≠ j)
    (link : Linked (shift i j F) r i j) :
    shift i j F = F ∨ rename (Equiv.swap i j) F = shift i j F := by
  by_contra! h
  obtain ⟨A,v,neg⟩ := forced_out L ne h.1
  obtain ⟨B,w,pos⟩ := forced_in L ne h.2
  exact neg ((link _ (consistent_orientation L hr ne) v w).mpr pos)

lemma inverse_general {P : Family n → Prop} (hr : 0 < r)
    (names : ∀ F : Family n, ∀ σ : Equiv.Perm (Fin n), P (rename σ F) → P F)
    (all : ∀ M : Family n, P M → ∀ i j : Fin n, i ≠ j → Linked M r i j)
    (L : Legal F r) (ne : i ≠ j) (h : P (shift i j F)) : P F := by
  rcases Linked.reverse L hr ne (all _ h i j ne) with eq|eq
  · rwa [eq] at h
  · exact names _ _ (eq.symm ▸ h)

lemma transfer_equality {P : Family n → Prop} {b : ℕ} (hr : 0 < r)
    (hn : r+2 ≤ n) (val : NontrivialValue n r b)
    (names : ∀ F : Family n, ∀ σ : Equiv.Perm (Fin n), P (rename σ F) → P F)
    (all : ∀ M : Family n, P M → ∀ i j : Fin n, i ≠ j → Linked M r i j)
    (base : ∀ G : Family n, Game G r → (outs G).Nonempty → b ≤ G.card → P G)
    (L : Legal F r) (C : LargeCover F) (bound : b ≤ F.card) : P F := by
  have s : Persists n r b P := by
    refine ⟨fun _ h _ _ _ ne => inverse_general hr names all h ne,names,?_⟩
    intro I J sub lo legal core prop
    have eq := eq_of_subset_of_card_le sub ((val.1 J legal (core.large hn)).trans lo)
    exact eq.symm ▸ prop
  exact s.apply hn hr base L C bound

#print axioms Linked.reverse
#print axioms transfer_equality

end Three
