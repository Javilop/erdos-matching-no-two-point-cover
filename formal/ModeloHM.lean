import Piso

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


variable {L E A : Edge n} {c : Fin n} {F : Family n}

/-- Remove the completions at one of two centres missing the exceptional edge. -/
def holes (L : Edge n) (c : Fin n) (E : Edge n) (k : ℕ) : Family n :=
  ((univ \ (E ∪ insert c L)).powersetCard k).image (insert c)

def hm (L : Edge n) (c : Fin n) (E : Edge n) (k : ℕ) : Family n :=
  insert E (meetFamily (insert c L) (k+1) \ holes L c E k)

lemma hole_edge (h : A ∈ holes L c E k) :
    A ∈ meetFamily (insert c L) (k+1) := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp h
  obtain ⟨s,e⟩ := mem_powersetCard.mp hb
  have hc : c ∉ B := fun h =>
    (mem_sdiff.mp (s h)).2 (mem_union_right _ (mem_insert_self _ _))
  exact meet_mem.mpr ⟨by rw [card_insert_of_notMem hc,e],
    fun d => disjoint_left.mp d (mem_insert_self _ _) (mem_insert_self _ _)⟩

lemma hole_test (h : A ∈ meetFamily (insert c L) (k+1)) (cl : c ∉ L)
    (ce : c ∉ E) :
    A ∈ holes L c E k ↔ Disjoint A L ∧ Disjoint A E := by
  constructor
  · intro hm
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hm
    have d : Disjoint B (E ∪ insert c L) := disjoint_left.mpr fun _ hv =>
      (mem_sdiff.mp ((mem_powersetCard.mp hb).1 hv)).2
    obtain ⟨b1,b2⟩ := disjoint_union_right.mp d
    exact ⟨disjoint_insert_left.mpr ⟨cl,(disjoint_insert_right.mp b2).2⟩,
      disjoint_insert_left.mpr ⟨ce,b1⟩⟩
  · rintro ⟨dl,de⟩
    obtain ⟨size,touch⟩ := meet_mem.mp h
    have cm : c ∈ A := by_contra fun nc => touch (disjoint_insert_right.mpr ⟨nc,dl⟩)
    refine mem_image.mpr ⟨A.erase c,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase cm⟩
    · intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hx
      rcases mem_union.mp hx with h|h
      · exact disjoint_left.mp de mem h
      · exact disjoint_left.mp dl mem ((mem_insert.mp h).resolve_left ne)
    · rw [card_erase_of_mem cm,size,Nat.add_sub_cancel]

lemma hm_formula (cl : c ∉ L) (ce : c ∉ E) :
    A ∈ hm L c E k ↔ A = E ∨ (A.card = k+1 ∧
        (¬ Disjoint A L ∨ (c ∈ A ∧ ¬ Disjoint A E))) := by
  rw [hm,mem_insert,mem_sdiff]
  apply or_congr_right
  constructor
  · rintro ⟨h,no⟩
    have hn := (hole_test h cl ce).not.mp no
    rw [meet_mem,disjoint_insert_right] at h
    tauto
  · rintro h
    have hd : A ∈ meetFamily (insert c L) (k+1) := by
      rw [meet_mem,disjoint_insert_right]; tauto
    exact ⟨hd,(hole_test hd cl ce).not.mpr (by tauto)⟩

lemma hm_size (l : L.card = 1) (sz : E.card = k+1) (cl : c ∉ L)
    (d : Disjoint E (insert c L)) :
    (hm L c E k).card + (n-(k+1+2)).choose k = star n (k+1) + 1 := by
  have in0 : holes L c E k ⊆ meetFamily (insert c L) (k+1) := fun _ h => hole_edge h
  have out0 : E ∉ meetFamily (insert c L) (k+1) \ holes L c E k :=
    fun h => (meet_mem.mp (mem_sdiff.mp h).1).2 d
  have three : (insert c L).card = 2 := by rw [card_insert_of_notMem cl,l]
  have count : (holes L c E k).card = (n-(k+1+2)).choose k := by
    unfold holes
    rw [card_image_of_injOn _,card_powersetCard,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,card_union_of_disjoint d,sz,three]
    intro a ha b hb eq
    have avoid (v) (hv : v ∈ (univ \ (E ∪ insert c L)).powersetCard k) : c ∉ v :=
      fun h => (mem_sdiff.mp ((mem_powersetCard.mp hv).1 h)).2
        (mem_union_right _ (mem_insert_self _ _))
    exact (erase_insert (avoid a ha)).symm.trans
      ((congrArg (fun z : Edge n => z.erase c) eq).trans (erase_insert (avoid b hb)))
  have le := card_le_card in0
  rw [meet_count three,count] at le
  rw [hm,card_insert_of_notMem out0,card_sdiff_of_subset in0,meet_count three,count]
  omega

end Three
