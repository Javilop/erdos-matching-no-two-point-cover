import Secciones

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


variable {F : Family n} {E : Edge n}

lemma outside_avoids (a : Edge n) (h : occ a 2 = 0) : Disjoint a (segment n 2) :=
  disjoint_left.mpr fun x hx h0 => Nat.not_lt_of_le ((empty_prefix a 2).mp h x hx)
    (segment_mem.mp h0)

lemma Game.deletion_out {H : Family (n+1)} (G : Game H r) (cap : r + 2 ≤ n)
    (ho : (outs H).Nonempty) : (outs (part H false)).Nonempty := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨am,ao⟩ := mem_filter.mp ha
  have move : ∃ b ∈ H, occ b 2 = 0 ∧ Fin.last n ∉ b := by
    by_cases hn : Fin.last n ∈ a
    · have hsize := card_union_le a (segment (n+1) 2)
      rw [G.uniform a am,segment_count (show 2 ≤ n+1 by omega)] at hsize
      have sub : ¬ (univ : Edge (n+1)) ⊆ a ∪ segment (n+1) 2 := by
        intro h
        have v := card_le_card h
        rw [card_univ,Fintype.card_fin] at v
        omega
      obtain ⟨i,_,hi⟩ := not_subset.mp sub
      have ia : i ∉ a := fun e => hi (mem_union_left _ e)
      have il : i < Fin.last n := lt_of_le_of_ne (Fin.le_last _) (fun e => ia (e.symm ▸ hn))
      refine ⟨_,G.sh _ _ il _ am hn ia,(empty_prefix _ _).mpr ?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with eq|hx
        · subst x
          exact Nat.le_of_not_gt fun h => hi (mem_union_right _ (segment_mem.mpr h))
        · exact (empty_prefix _ _).mp ao x (mem_of_mem_erase hx)
      · exact fun h => (mem_erase.mp ((mem_insert.mp h).resolve_left il.ne')).1 rfl
    · exact ⟨a,am,ao,hn⟩
  obtain ⟨b,hb,h0,hl⟩ := move
  let c := univ.filter (fun i : Fin n => i.castSucc ∈ b)
  have he : lifted false c = b := by
    ext x
    induction x using Fin.lastCases with
    | last => simp [lifted,hl]
    | cast t => rw [lower_in]; simp [c]
  rw [outs_part _ _ (by omega)]
  exact ⟨c,mem_part.mpr (he.symm ▸ mem_filter.mpr ⟨hb,h0⟩)⟩

lemma Game.outside_cost (G : Game F (k+1)) (hn : 3*(k+1) ≤ n)
    (ho : (outs F).Nonempty) :
    F.card + (n-(k+1)-2).choose k ≤ star n (k+1) + (outs F).card := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨am,ao⟩ := mem_filter.mp ha
  have sz := G.uniform _ am
  have h := many_missing (k:=k) (by omega) (outside_avoids _ ao) (by omega) (G.blocks am)
  rw [sz] at h
  have p := distance_id F (meetFamily (segment n 2) (k+1))
  rw [meet_count (segment_count (by omega : 2 ≤ n))] at p
  rw [outs_eq G.uniform]
  unfold distance at p
  omega

lemma Game.link_cost {H : Family (n+1)} (G : Game H (k+2))
    (cap : 3*(k+2) ≤ n+1) (ho : (outs (part H false)).Nonempty)
    (zero : ¬ (outs (part H true)).Nonempty) :
    (part H true).card + (n-(k+2)-2).choose k ≤ star n (k+1) := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨am,ao⟩ := mem_filter.mp ha
  have sz : a.card = k+2 := by simpa [lifted] using G.uniform _ (mem_part.mp am)
  have h := many_missing (k:=k) (by omega) (outside_avoids _ ao) (by omega)
    (G.blocks_link cap am)
  rw [sz] at h
  have u : ∀ a ∈ part H true, a.card = k+1 := by
    intro b hb
    simpa [lifted] using G.uniform _ (mem_part.mp hb)
  have sub := not_nonempty_iff_eq_empty.mp zero
  rw [outs_eq u] at sub
  rw [card_sdiff_of_subset (sdiff_eq_empty_iff_subset.mp sub),
    meet_count (segment_count (by omega : 2 ≤ n))] at h
  have le := card_le_card (sdiff_eq_empty_iff_subset.mp sub)
  rw [meet_count (segment_count (by omega : 2 ≤ n))] at le
  omega

end Three
