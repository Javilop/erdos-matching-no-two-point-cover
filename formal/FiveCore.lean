import Unicidad

open Finset Erdos1020Proof
namespace Three.Low
variable {n r : ℕ} {T A : Edge n}

def twoFive (n r : ℕ) :=
  n.choose r - ((n-5).choose r + 5 * (n-5).choose (r-1))

noncomputable def thick (T : Edge n) (r : ℕ) : Family n := by
  classical
  exact ((univ : Edge n).powersetCard r).filter (fun a => 2 ≤ (a ∩ T).card)

lemma mem_thick : A ∈ thick T r ↔ A.card = r ∧ 2 ≤ (A ∩ T).card := by
  simp [thick]

lemma thick_legal (size : T.card = 5) : Legal (thick T r) r := by
  refine ⟨fun _ h => (mem_thick.mp h).1,?_⟩
  rintro ⟨M,sub,sz,dis⟩
  have ds : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ T) := by
    intro a ha b hb ne
    exact Disjoint.mono inter_subset_left inter_subset_left (dis ha hb ne)
  have inc : M.biUnion (fun a => a ∩ T) ⊆ T := by
    intro x h
    obtain ⟨a,_,he⟩ := mem_biUnion.mp h
    exact (mem_inter.mp he).2
  have le : 6 ≤ T.card := by
    calc
      6 = ∑ _ ∈ M, (2:ℕ) := by simp [sz]
      _ ≤ ∑ a ∈ M, (a ∩ T).card := sum_le_sum fun _ ha => (mem_thick.mp (sub ha)).2
      _ = _ := (card_biUnion ds).symm
      _ ≤ _ := card_le_card inc
  omega

lemma thick_cover (size : T.card = 5) (hr : 2 ≤ r) (hn : r+2 ≤ n) :
    LargeCover (thick T r) := by
  intro C hc all
  have two : 2 ≤ (T \ C).card := by have := le_card_sdiff C T;omega
  obtain ⟨L,sub,ll⟩ := exists_subset_card_eq two
  have inc : L ⊆ univ \ C := fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (sub h)).2⟩
  have room : r ≤ (univ \ C).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
  obtain ⟨E,he,hc',sz⟩ := exists_subsuperset_card_eq inc (ll.le.trans hr) room
  have ee : L ⊆ E ∩ T := fun _ h => mem_inter.mpr ⟨he h, (mem_sdiff.mp (sub h)).1⟩
  apply all E (mem_thick.mpr ⟨sz,ll.ge.trans (card_le_card ee)⟩)
  exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (hc' h)).2

lemma thick_large (size : T.card = 5) : twoFive n r ≤ (thick T r).card := by
  classical
  let U := (univ : Edge n) \ T
  let B := U.powersetCard r
  let D := T ×ˢ U.powersetCard (r-1)
  let V := D.image (fun p => insert p.1 p.2)
  have cover : (univ : Edge n).powersetCard r ⊆ (B ∪ V) ∪ thick T r := by
    intro A h
    have sz := (mem_powersetCard.mp h).2
    rw [mem_union]
    by_cases ok : 2 ≤ (A ∩ T).card
    · exact Or.inr (mem_thick.mpr ⟨sz,ok⟩)
    left
    rw [mem_union]
    by_cases nonempty : (A ∩ T).Nonempty
    · right
      obtain ⟨i,hi⟩ := nonempty
      obtain ⟨ha,ht⟩ := mem_inter.mp hi
      have low : A.erase i ⊆ U := by
        intro j hj
        obtain ⟨hji,ja⟩ := mem_erase.mp hj
        exact mem_sdiff.mpr ⟨mem_univ _,fun jt => hji (card_le_one.mp (by omega : (A ∩ T).card ≤ 1)
          j (mem_inter.mpr ⟨ja,jt⟩) i hi)⟩
      have eq : (A.erase i).card = r-1 := by rw [card_erase_of_mem ha,sz]
      exact mem_image.mpr ⟨(i,A.erase i),mem_product.mpr ⟨ht,mem_powersetCard.mpr ⟨low,eq⟩⟩,
        insert_erase ha⟩
    · exact Or.inl (mem_powersetCard.mpr ⟨fun j hj => mem_sdiff.mpr
        ⟨mem_univ _, fun hj' => nonempty ⟨j,mem_inter.mpr ⟨hj,hj'⟩⟩⟩,sz⟩)
  have u : U.card = n-5 := by
    dsimp [U]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size]
  have bc : B.card = (n-5).choose r := by simp [B,u]
  have vc : V.card ≤ 5 * (n-5).choose (r-1) := by
    calc
      V.card ≤ D.card := card_image_le
      _ = _ := by simp [D,size,u]
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_powersetCard,card_univ,Fintype.card_fin] at total
  have mid := card_union_le B V
  unfold twoFive
  omega

#print axioms thick_legal
#print axioms thick_cover
#print axioms thick_large
end Three.Low
