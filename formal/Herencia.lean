import Recorte

open Finset Erdos1020Proof
namespace Three
variable {n r : ℕ}

lemma no_one {F : Family n} (G : Game F 1) (h : (outs F).Nonempty) : False := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨hf,ho⟩ := mem_filter.mp ha
  apply G.no3 hf hf hf
  intro t _
  have small := (occ_cap A t).trans (G.uniform _ hf).le
  by_cases le : t ≤ 2
  · have z : occ A t = 0 := (empty_prefix _ _).mpr
      (fun x hx => le.trans ((empty_prefix _ _).mp ho x hx))
    omega
  · omega

lemma to_tail {A : Edge (n+1)} (hl : Fin.last n ∉ A) :
    ∃ B : Edge n, lifted false B = A := by
  let c := univ.filter (fun i : Fin n => i.castSucc ∈ A)
  refine ⟨c,?_⟩
  ext x
  induction x using Fin.lastCases with
  | last => simp [lifted,hl]
  | cast t => rw [lower_in]; simp [c]

/-- At least two outside sets survive deletion of the last point. -/
lemma Game.far_deletion {H : Family (n+1)} (G : Game H r) (cap : r + 3 ≤ n)
    (ho : Far H r) : Far (part H false) r := by
  obtain ⟨A,hA,y,hy,sy⟩ := ho
  obtain ⟨af,ao⟩ := mem_filter.mp hA
  have move : ∃ B ∈ outs H, Fin.last n ∉ B ∧ ∃ x ∈ B, r+2 ≤ x.val := by
    by_cases hn : Fin.last n ∈ A
    · let q : Fin (n+1) := ⟨r+2,by omega⟩
      have ql : q < Fin.last n := show r+2 < n by omega
      have qv : q.val = r + 2 := rfl
      have sel : ∃ i : Fin (n+1), i ∉ A ∧ 2 ≤ i.val ∧ (q ∈ A ∨ i=q) := by
        by_cases qa : q ∈ A
        · have hs := card_union_le A (segment (n+1) 2)
          rw [G.uniform _ af,segment_count (show 2 ≤ n+1 by omega)] at hs
          have sub : ¬ (univ : Edge (n+1)) ⊆ A ∪ segment (n+1) 2 := by
            intro h
            have v := card_le_card h
            rw [card_univ,Fintype.card_fin] at v
            omega
          obtain ⟨i,_,hi⟩ := not_subset.mp sub
          exact ⟨i,fun h => hi (mem_union_left _ h),
            Nat.le_of_not_gt fun h => hi (mem_union_right _ (segment_mem.mpr h)),Or.inl qa⟩
        · exact ⟨q,qa,by omega,Or.inr rfl⟩
      obtain ⟨i,ia,iv,h⟩ := sel
      have il : i < Fin.last n := lt_of_le_of_ne (Fin.le_last _) (fun e => ia (e.symm ▸ hn))
      refine ⟨_,mem_filter.mpr ⟨G.sh _ _ il _ af hn ia,(empty_prefix _ _).mpr ?_⟩,
        fun h => (mem_erase.mp ((mem_insert.mp h).resolve_left il.ne')).1 rfl,q,?_,qv.ge⟩
      · intro x hx
        rcases mem_insert.mp hx with eq|hx
        · exact eq.symm ▸ iv
        · exact (empty_prefix _ _).mp ao x (mem_of_mem_erase hx)
      · rcases h with h | rfl
        · exact mem_insert_of_mem (mem_erase.mpr ⟨ql.ne,h⟩)
        · exact mem_insert_self _ _
    · exact ⟨A,mem_filter.mpr ⟨af,ao⟩,hn,y,hy,sy⟩
  obtain ⟨B,hB,hl,x,hx,hv⟩ := move
  obtain ⟨C,e⟩ := to_tail hl
  have mem : C ∈ outs (part H false) := by
    rw [outs_part _ _ (by omega),mem_part,e]
    exact hB
  refine ⟨C,mem,?_⟩
  induction x using Fin.lastCases with
  | last => exact (hl hx).elim
  | cast x =>
    rw [← e,lower_in] at hx
    exact ⟨x,hx,hv⟩

lemma shift_full {F : Family n} (G : Game F r) (h : ¬ (outs F).Nonempty)
    (cap : 2 ≤ n) : F.card ≤ star n r := by
  have sub := not_nonempty_iff_eq_empty.mp h
  rw [outs_eq G.uniform] at sub
  have e := card_le_card (sdiff_eq_empty_iff_subset.mp sub)
  rwa [meet_count (segment_count cap)] at e

lemma outsider_one {F : Family n} {k : ℕ} (G : Game F (k+1)) (hn : 3*(k+1) ≤ n)
    (ho : (outs F).Nonempty) (no : ¬ Far F (k+1)) :
    F.card + (n-(k+1)-2).choose k ≤ star n (k+1) + 1 := by
  exact (G.outside_cost hn ho).trans (Nat.add_le_add_left (few G (by omega) no) _)

#print axioms Game.far_deletion
end Three
