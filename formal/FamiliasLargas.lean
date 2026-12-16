import Parametros

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}


variable {L M E D A B S T : Edge n} {c d i j : Fin n} {F : Family n}

noncomputable def longAt (L : Edge n) (r : ℕ) (c : Fin n) : Finset (Family n) :=
  ((univ \ insert c L).powersetCard r).image (fun E => hybrid L c E r)

noncomputable def longOver (L : Edge n) (r : ℕ) : Finset (Family n) :=
  (univ \ L).biUnion (longAt L r)

lemma away_iff {U : Edge n} : E ∈ (univ \ U).powersetCard r ↔
    Disjoint E U ∧ E.card = r := by
  rw [mem_powersetCard]
  exact and_congr_left' ⟨fun h => disjoint_left.mpr fun _ m => (mem_sdiff.mp (h m)).2,
    fun h => fun _ m => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp h m⟩⟩

lemma long_mem (l : L.card = 1) (cl : c ∉ L) (hr : 3 ≤ r) :
    F ∈ longAt L r c ↔ ∃ E, Seeds L c E r ∧ E.card = r ∧ F = hybrid L c E r := by
  constructor
  · intro p
    obtain ⟨E,h,rfl⟩ := mem_image.mp p
    obtain ⟨d,e⟩ := away_iff.mp h
    exact ⟨E,⟨l,cl,d,hr,e⟩,e,rfl⟩
  · rintro ⟨E,s,e,rfl⟩
    exact mem_image.mpr ⟨E,away_iff.mpr ⟨s.away,e⟩,rfl⟩

lemma long_over_mem (l : L.card = 1) (hr : 3 ≤ r) :
    F ∈ longOver L r ↔ ∃ c E, Seeds L c E r ∧ E.card = r ∧ F = hybrid L c E r := by
  rw [longOver,mem_biUnion]
  constructor
  · rintro ⟨c,m,h⟩
    exact ⟨c,(long_mem l (mem_sdiff.mp m).2 hr).mp h⟩
  · rintro ⟨c,E,s,e,h⟩
    exact ⟨c,mem_sdiff.mpr ⟨mem_univ _,s.separate⟩,(long_mem l s.separate hr).mpr ⟨E,s,e,h⟩⟩

lemma long_number (l : L.card = 1) (cl : c ∉ L) (hr : 3 ≤ r) (hn : 3*r+1 ≤ n) :
    (longAt L r c).card = (n-2).choose r := by
  unfold longAt
  have t : (insert c L).card = 2 := by rw [card_insert_of_notMem cl,l]
  rw [card_image_iff.mpr,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,t]
  intro E he D hd eq
  obtain ⟨a,e⟩ := away_iff.mp he
  obtain ⟨b,f⟩ := away_iff.mp hd
  have s : Seeds L c E r := ⟨l,cl,a,hr,e⟩
  exact (s.long_unique ⟨l,cl,b,hr,f⟩ hn eq e f).2.2

lemma long_total (l : L.card = 1) (hr : 3 ≤ r) (hn : 3*r+1 ≤ n) :
    (longOver L r).card = (n-1) * (n-2).choose r := by
  have dis : (↑(univ \ L) : Set (Fin n)).PairwiseDisjoint (longAt L r) := by
    intro c u d v ne
    apply disjoint_left.mpr
    intro F a b
    obtain ⟨E,s,e,f⟩ := (long_mem l (mem_sdiff.mp u).2 hr).mp a
    obtain ⟨D,t,d',g⟩ := (long_mem l (mem_sdiff.mp v).2 hr).mp b
    exact ne (s.long_unique t hn (f.symm.trans g) e d').2.1
  unfold longOver
  rw [card_biUnion dis]
  calc
    _ = ∑ _ ∈ univ \ L, (n-2).choose r :=
      sum_congr rfl fun _ m => long_number l (mem_sdiff.mp m).2 hr hn
    _ = _ := by
      rw [sum_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,l,
        smul_eq_mul]

#print axioms long_total

end Three
