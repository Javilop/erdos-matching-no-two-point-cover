import ModeloHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


variable {L E A : Edge n} {c : Fin n} {F : Family n}

/-- One unrestricted centre and an intersecting remainder. -/
lemma forbid_three (l : L.card = 1)
    (tail : ∀ a ∈ F, Disjoint a L → ∀ b ∈ F, Disjoint b L → a ≠ b → ¬ Disjoint a b) :
    ¬ HasMatching F 3 := by
  rintro ⟨M,sub,sz,dis⟩
  let S := M.filter (fun a => ¬ Disjoint a L)
  have ss : S ⊆ M := filter_subset _ _
  have small : (M \ S).card ≤ 1 := by
    refine card_le_one.mpr ?_
    have held (a) (ha : a ∈ M \ S) : a ∈ M ∧ Disjoint a L := by
      obtain ⟨h,no⟩ := mem_sdiff.mp ha
      exact ⟨h,by_contra fun ne => no (mem_filter.mpr ⟨h,ne⟩)⟩
    intro a ha b hb
    obtain ⟨ma,da⟩ := held a ha
    obtain ⟨mb,db⟩ := held b hb
    exact by_contra fun ne => tail a (sub ma) da b (sub mb) db ne (dis ma mb ne)
  have ds : (↑S : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ L) := by
    intro a ha b hb ne
    exact Disjoint.mono inter_subset_left inter_subset_left (dis (ss ha) (ss hb) ne)
  have inc : S.biUnion (fun a => a ∩ L) ⊆ L := by
    intro x h
    obtain ⟨a,_,he⟩ := mem_biUnion.mp h
    exact (mem_inter.mp he).2
  have large : S.card ≤ L.card := by
    calc
      _ = ∑ _ ∈ S, (1:ℕ) := by simp
      _ ≤ ∑ a ∈ S, (a ∩ L).card := sum_le_sum fun _ ha =>
        card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp ha).2)
      _ = _ := (card_biUnion ds).symm
      _ ≤ _ := card_le_card inc
  rw [card_sdiff_of_subset ss] at small
  omega

lemma hm_ok (l : L.card = 1) (sz : E.card = k+1) (cl : c ∉ L)
    (d : Disjoint E (insert c L)) : Legal (hm L c E k) (k+1) := by
  have ce := (disjoint_insert_right.mp d).1
  constructor
  · intro a ha
    rcases (hm_formula cl ce).mp ha with he | h
    · exact he.symm ▸ sz
    · exact h.1
  · apply forbid_three l
    have H (a) (ha : a ∈ hm L c E k) (dl : Disjoint a L) :
        a = E ∨ (c ∈ a ∧ ¬ Disjoint a E) := by
      rcases (hm_formula cl ce).mp ha with he | h
      · exact Or.inl he
      · exact Or.inr (h.2.resolve_left (not_not.mpr dl))
    intro a ha da b hb db ne sep
    rcases H a ha da with rfl|a1
    · rcases H b hb db with e|b1
      · exact ne e.symm
      · exact b1.2 sep.symm
    · rcases H b hb db with e|b1
      · exact a1.2 (e ▸ sep)
      · exact disjoint_left.mp sep a1.1 b1.1

/-- Fill a short prescribed set to one edge avoiding U. -/
lemma grow {U : Edge n} (hr : A.card ≤ r) (ha : Disjoint A U)
    (hn : r + U.card ≤ n) :
    ∃ B : Edge n, A ⊆ B ∧ Disjoint B U ∧ B.card = r := by
  have sub : A ⊆ univ \ U := fun _ h => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp ha h⟩
  have enough : r ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
  obtain ⟨B,hb,hs,h⟩ := exists_subsuperset_card_eq sub hr enough
  exact ⟨B,hb,disjoint_left.mpr fun _ hv => (mem_sdiff.mp (hs hv)).2,h⟩

lemma hm_cover (l : L.card = 1) (sz : E.card = k+1) (cl : c ∉ L)
    (d : Disjoint E (insert c L)) (hk : 1 ≤ k) (hn : k+1+2 ≤ n) :
    LargeCover (hm L c E k) := by
  intro U small hits
  have ce := (disjoint_insert_right.mp d).1
  have incl : L ⊆ U := by
    intro x hx
    by_contra no
    obtain ⟨B,hb,hs,h⟩ := grow (r:=k+1) (A:={x}) (U:=U)
      (by rw [card_singleton]; omega) (by simpa using no) (by omega)
    have hF : B ∈ hm L c E k := (hm_formula cl ce).mpr <| Or.inr
      ⟨h,Or.inl fun sep => disjoint_left.mp sep (hb (mem_singleton_self _)) hx⟩
    exact hits B hF hs
  obtain ⟨a,ae,au⟩ := not_disjoint_iff.mp
    (hits E (mem_insert_self _ _))
  have al : a ∉ L := disjoint_left.mp (disjoint_insert_right.mp d).2 ae
  have eq : insert a L = U := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨au,incl⟩) (by rw [card_insert_of_notMem al,l]; exact small)
  have cu : c ∉ U := by
    rw [← eq,mem_insert]
    exact not_or.mpr ⟨fun e => ce (e.symm ▸ ae),cl⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (E.erase a).card by rw [card_erase_of_mem ae,sz]; omega)
  obtain ⟨ne,be⟩ := mem_erase.mp hb
  have bu : b ∉ U := by
    rw [← eq,mem_insert]
    exact not_or.mpr ⟨ne,disjoint_left.mp (disjoint_insert_right.mp d).2 be⟩
  obtain ⟨B,inc,ds,bz⟩ := grow (r:=k+1) (A:={c,b}) (U:=U)
    (by have p := card_insert_le c ({b} : Edge n); rw [card_singleton] at p; omega)
    (by simp [disjoint_insert_left,cu,bu]) (by omega)
  have hF : B ∈ hm L c E k := (hm_formula cl ce).mpr <| Or.inr
    ⟨bz,Or.inr ⟨inc (mem_insert_self _ _),fun s =>
      disjoint_left.mp s (inc (by simp)) be⟩⟩
  exact hits B hF ds

end Three
