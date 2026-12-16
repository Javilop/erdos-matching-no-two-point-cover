import Testigos
import Mathlib.Logic.Equiv.Fintype

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

variable {F : Family n} {i j : Fin n}

def Core (F : Family n) (r : ℕ) := (segment n (r+2)).powersetCard r ⊆ F

lemma insert_core (hn : r+2 ≤ n) (hr : 0 < r)
    (L : Legal F r) (U : Witnesses F (segment n 3)) (S : LocalShift F (segment n 3)) :
    ∃ G : Family n, F.card ≤ G.card ∧ Legal G r ∧ Core G r := by
  let W := segment n 3
  let T := segment n (r+2)
  let G := F ∪ T.powersetCard r
  have sw : W ⊆ T := fun _ h => segment_mem.mpr ((segment_mem.mp h).trans_le (by omega))
  have ws : W.card = 3 := segment_count (by omega)
  have ts : T.card = r+2 := segment_count hn
  have hit (a : Edge n) (ha : a ∈ G) : 1 ≤ (a ∩ W).card := by
    rcases mem_union.mp ha with h|h
    · exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (U.cover a h))
    · obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
      have h1 := card_le_card (union_subset sub sw)
      have h2 := card_union_add_card_inter a W
      omega
  have more (a : Edge n) (ha : a ∈ G) (h : a ∉ F) : 1 < (a ∩ W).card := by
    by_contra hb
    have := hit a ha
    obtain ⟨w,hw⟩ := card_eq_one.mp (show (a ∩ W).card = 1 by omega)
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ((mem_union.mp ha).resolve_left h)
    exact h (core_single hn hr L U S sub sz hw)
  refine ⟨G,card_le_card subset_union_left,⟨?_,?_⟩,subset_union_right⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact L.unif a h
    · exact (mem_powersetCard.mp h).2
  · rintro ⟨M,sub,H,pr⟩
    by_cases h : M ⊆ F
    · exact L.free ⟨M,h,H,pr⟩
    obtain ⟨a,ha,hf⟩ := not_subset.mp h
    have ds : (↑M : Set (Edge n)).PairwiseDisjoint (fun b => b ∩ W) := by
      intro b hb c hc ne
      exact Disjoint.mono inter_subset_left inter_subset_left (pr hb hc ne)
    have c : M.biUnion (fun e => e ∩ W) ⊆ W := by
      intro x hx
      obtain ⟨a,_,he⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp he).2
    have bad : W.card < W.card := calc
      W.card = ∑ _ ∈ M, (1:ℕ) := by simp [ws,H]
      _ < ∑ b ∈ M, (b ∩ W).card := sum_lt_sum
          (fun b hb => hit b (sub hb)) ⟨a,ha,more a (sub ha) hf⟩
      _ = _ := (card_biUnion ds).symm
      _ ≤ _ := card_le_card c
    exact bad.false

lemma Core.shifted (h : Core F r) (hij : i < j) : Core (shift i j F) r := by
  intro a ha
  apply UV.mem_compression.mpr
  left
  refine ⟨h ha,?_⟩
  rw [compress_singleton_eq i j hij.ne]
  split
  · next c =>
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
    apply h
    apply mem_powersetCard.mpr
    have hi : i ∈ segment n (r+2) :=
      segment_mem.mpr (lt_trans (show i.val < j.val from hij) (segment_mem.mp (sub c.1)))
    refine ⟨insert_subset hi (Subset.trans (erase_subset _ _) sub),?_⟩
    rw [card_insert_of_notMem (fun v => c.2 (mem_of_mem_erase v)),card_erase_add_one c.1,sz]
  · exact h ha

lemma close_core (hn : r+2 ≤ n) (hr : 0 < r) (L : Legal F r) (K : Core F r) :
    ∃ G : Family n, G.card = F.card ∧ Game G r ∧ (outs G).Nonempty := by
  let P (G : Family n) := G.card = F.card ∧ Legal G r ∧ Core G r
  obtain ⟨G,⟨hc,lg,kg⟩,mi⟩ := min_choice P (F := F) ⟨rfl,L,K⟩
  refine ⟨G,hc,⟨hr,?_,lg.unif,lg.free⟩,?_⟩
  · intro i j ij a ha ja ia
    by_contra hb
    exact (weight_shift_lt i j ij G a ha ja ia hb).not_ge
      (mi _ ⟨(card_shift i j G).trans hc,lg.move ij.ne,kg.shifted ij⟩)
  · let a := segment n (r+2) \ segment n 2
    have sub : segment n 2 ⊆ segment n (r+2) :=
      fun x h => segment_mem.mpr ((segment_mem.mp h).trans_le (by omega))
    have sz : a.card = r := by
      unfold a
      rw [card_sdiff_of_subset sub,segment_count hn,segment_count (show 2 ≤ n by omega)]
      omega
    refine ⟨a,mem_filter.mpr ⟨kg (mem_powersetCard.mpr ⟨sdiff_subset,sz⟩),?_⟩⟩
    apply (empty_prefix _ _).mpr
    intro x hx
    exact le_of_not_gt (fun hl => (mem_sdiff.mp hx).2 (segment_mem.mpr hl))

/-- Passage to a shifted family with an outside member, even if ordinary
    shifting would lower the transversal number. -/
theorem shifted_nontrivial (hn : r+2 ≤ n) (hr : 0 < r) (L : Legal F r) (C : LargeCover F) :
    ∃ G : Family n, F.card ≤ G.card ∧ Game G r ∧ (outs G).Nonempty := by
  let P (H : Family n) := H.card = F.card ∧ Legal H r ∧ LargeCover H
  obtain ⟨H,⟨hc,lh,ch⟩,mi⟩ := min_choice P (F := F) ⟨rfl,L,C⟩
  by_cases sh : IsLeftShifted H
  · refine ⟨H,hc.ge,⟨hr,sh,lh.unif,lh.free⟩,?_⟩
    have h := ch (segment n 2) (segment_count (show 2 ≤ n by omega)).le
    unfold Hits at h
    push Not at h
    obtain ⟨a,ha,d⟩ := h
    refine ⟨a,mem_filter.mpr ⟨ha,(empty_prefix _ _).mpr ?_⟩⟩
    exact fun x hx => le_of_not_gt (fun t => disjoint_left.mp d hx (segment_mem.mpr t))
  unfold IsLeftShifted at sh
  push Not at sh
  obtain ⟨i,j,ij,a,ha,ja,ia,hb⟩ := sh
  have drop : ¬ LargeCover (shift i j H) := fun hc' =>
    (weight_shift_lt i j ij H a ha ja ia hb).not_ge
      (mi _ ⟨(card_shift i j H).trans hc,lh.move ij.ne,hc'⟩)
  obtain ⟨W,hw,wi⟩ := old_or_three ij.ne ch drop
  obtain ⟨σ,e⟩ := Equiv.Perm.exists_map_finset_eq W (segment n 3)
    (hw.trans (segment_count (by omega)).symm)
  have w := wi.rename_to σ
  rw [e] at w
  obtain ⟨J,cj,lj,wj,sj⟩ := witness_shift (lh.rename_to σ) w
  rw [rename_size,hc] at cj
  obtain ⟨K,ck,lk,wk⟩ := insert_core hn hr lj wj sj
  obtain ⟨G,cg,lg,go⟩ := close_core hn hr lk wk
  exact ⟨G,by omega,lg,go⟩

#print axioms shifted_nontrivial
end Three
