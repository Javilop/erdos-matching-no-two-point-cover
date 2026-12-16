import Listas
import ModeloHM

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {F : Family n} {E : Edge n}

theorem exact_holes (hn : 2 ≤ n) (e : Disjoint E (segment n 2))
    (cap : 2*k+1 ≤ n - E.card - 2) (bl : Blocks F E)
    (loss : (meetFamily (segment n 2) (k+1) \ F).card ≤ (n-E.card-2).choose k) :
    ∃ c ∈ segment n 2, meetFamily (segment n 2) (k+1) \ F =
      holes ((segment n 2).erase c) c E k := by
  let t := n - E.card - 2
  let U := (univ : Edge n) \ (E ∪ segment n 2)
  have size : U.card = t := by
    unfold U t
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint e,segment_count hn,
      card_univ,Fintype.card_fin,Nat.sub_sub]
  let d := (equivFinOfCardEq size).symm
  let f : Fin t ↪ Fin n := ⟨fun x => (d x).val,fun _ _ h => d.injective (Subtype.ext h)⟩
  let c (i : Fin 2) : Fin n := ⟨i.val,i.isLt.trans_le hn⟩
  have ci : Function.Injective c := fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
  have cm (i) : c i ∈ segment n 2 := segment_mem.mpr i.isLt
  have tail (v : Edge t) : Disjoint (v.map f) (E ∪ segment n 2) := by
    apply disjoint_left.mpr
    intro x h
    obtain ⟨z,_,rfl⟩ := mem_map.mp h
    exact (mem_sdiff.mp (d z).property).2
  have miss (i) (v : Edge t) : c i ∉ v.map f :=
    fun h => disjoint_left.mp (tail v) h (mem_union_right _ (cm i))
  let lift (i) (v : Edge t) := insert (c i) (v.map f)
  have inj (i) : Function.Injective (lift i) := by
    intro a b h
    have e0 := congrArg (fun z : Edge n => z.erase (c i)) h
    simp only [lift, erase_insert (miss i _)] at e0
    exact map_injective f e0
  let H (i) := ((univ : Edge t).powersetCard k).filter (fun a => lift i a ∉ F)
  have sz (i) (a) (ha : a ∈ H i) : a.card = k :=
    (mem_powersetCard.mp (mem_filter.mp ha).1).2
  have block : HitsDraw H k := by
    intro a ha ds
    have v := bl (fun i => lift i (a i))
    have first (i) : Disjoint E (lift i (a i)) := by
      exact disjoint_insert_right.mpr ⟨fun h => disjoint_left.mp e h (cm i),
        (disjoint_union_right.mp (tail (a i))).1.symm⟩
    have rest (i j) (ne : i ≠ j) : Disjoint (lift i (a i)) (lift j (a j)) := by
      apply disjoint_insert_left.mpr
      refine ⟨fun h => ?_,disjoint_insert_right.mpr
        ⟨miss j _,(disjoint_map f).mpr (ds i j ne)⟩⟩
      exact miss i _ ((mem_insert.mp h).resolve_left (ci.ne ne))
    obtain ⟨i,hi⟩ := not_forall.mp (v first rest)
    exact ⟨i,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha i⟩,hi⟩⟩
  let L (i) := (H i).image (lift i)
  have sep : (↑(univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,he⟩ := mem_image.mp hb
    have hi : c i ∈ lift j w := he.symm ▸ (mem_insert_self _ _ : c i ∈ lift i v)
    exact miss i _ ((mem_insert.mp hi).resolve_left (ci.ne ne))
  have sub : univ.biUnion L ⊆ meetFamily (segment n 2) (k+1) \ F := by
    intro a ha
    obtain ⟨i,_,h⟩ := mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    refine mem_sdiff.mpr ⟨meet_mem.mpr ⟨?_,fun d0 =>
      disjoint_left.mp d0 (mem_insert_self _ _) (cm i)⟩,(mem_filter.mp hv).2⟩
    unfold lift
    rw [card_insert_of_notMem (miss i v),card_map,sz i _ hv]
  have hi := card_le_card sub
  rw [card_biUnion sep] at hi
  simp only [L,card_image_of_injective _ (inj _)] at hi
  obtain ⟨i,all⟩ := one_full_list sz cap block (hi.trans loss)
  have hc : (H i).card = t.choose k := by
    have same : H i = (univ : Edge t).powersetCard k := by
      exact Subset.antisymm (filter_subset _ _) (fun _ hv => all _ (mem_powersetCard.mp hv).2)
    rw [same,card_powersetCard,card_univ,Fintype.card_fin]
  have count : (L i).card = t.choose k := by
    exact (card_image_of_injective _ (inj i)).trans hc
  have sm : L i ⊆ meetFamily (segment n 2) (k+1) \ F :=
    fun _ h => sub (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have eq := eq_of_subset_of_card_le sm (loss.trans count.ge)
  refine ⟨c i,cm i,eq.symm.trans ?_⟩
  rw [holes,insert_erase (cm i)]
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    apply mem_image.mpr
    refine ⟨v.map f,mem_powersetCard.mpr ⟨?_,(card_map _).trans (sz _ _ hv)⟩,rfl⟩
    exact fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (tail v) hx⟩
  · apply card_image_le.trans
    rw [count,card_powersetCard]
    exact (congrArg (fun m => Nat.choose m k) size).le

lemma decomposition {c : Fin n} (F : Family n) (u : ∀ a ∈ F, a.card = k+1)
    (miss : meetFamily (segment n 2) (k+1) \ F = holes ((segment n 2).erase c) c E k) :
    F = outs F ∪ (meetFamily (segment n 2) (k+1) \ holes ((segment n 2).erase c) c E k) := by
  rw [outs_eq u,← miss]
  ext
  simp only [mem_sdiff,mem_union]
  tauto

lemma holes_and_outs (F : Family n) (u : ∀ a ∈ F, a.card = r) (hn : 2 ≤ n) :
    (meetFamily (segment n 2) r \ F).card + F.card =
      star n r + (outs F).card := by
  rw [outs_eq u]
  have h := distance_id F (meetFamily (segment n 2) r)
  rw [meet_count (segment_count hn)] at h
  unfold distance at h
  omega

#print axioms exact_holes

end Three
