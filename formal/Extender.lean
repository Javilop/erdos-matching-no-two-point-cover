import Uniformes

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}



variable {F : Family n} {i j : Fin n} {C : Edge n} {b : ℕ} {P : Family n → Prop}

structure Persists (n r b : ℕ) (P : Family n → Prop) : Prop where
  moves : ∀ F : Family n, Legal F r → b ≤ F.card →
    ∀ i j : Fin n, i ≠ j → P (shift i j F) → P F
  names : ∀ F : Family n, ∀ σ : Equiv.Perm (Fin n), P (rename σ F) → P F
  enlarge : ∀ F H : Family n, F ⊆ H → b ≤ F.card → Legal H r → Core H r → P H → P F

lemma Persists.localized (A : Persists n r b P) (L : Legal F r)
    (U : Witnesses F C) (bound : b ≤ F.card) (bad : ¬P F) :
    ∃ G, G.card = F.card ∧ Legal G r ∧ Witnesses G C ∧ LocalShift G C ∧ ¬P G := by
  let Q (G : Family n) := G.card = F.card ∧ Legal G r ∧ Witnesses G C ∧ ¬P G
  obtain ⟨G,⟨hc,lg,ug,ng⟩,mi⟩ := min_choice Q (F := F) ⟨rfl,L,U,bad⟩
  refine ⟨G,hc,lg,ug,?_,ng⟩
  intro i j ij hi hj a ha ja ia
  by_contra hb
  exact (weight_shift_lt i j ij G a ha ja ia hb).not_ge
    (mi _ ⟨(card_shift i j G).trans hc,lg.move ij.ne,ug.move ij.ne hi hj,
      fun p => ng (A.moves G lg (by omega) i j ij.ne p)⟩)

lemma fill_core (hn : r+2 ≤ n) (hr : 0 < r)
    (L : Legal F r) (U : Witnesses F (segment n 3)) (S : LocalShift F (segment n 3)) :
    ∃ G : Family n, F ⊆ G ∧ Legal G r ∧ Core G r := by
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
  refine ⟨G,subset_union_left,⟨?_,?_⟩,subset_union_right⟩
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


lemma Core.large (hn : r+2 ≤ n) (K : Core F r) : LargeCover F := by
  intro U small hit
  have a := le_card_sdiff U (segment n (r+2))
  rw [segment_count hn] at a
  obtain ⟨M,sub,sz⟩ := exists_subset_card_eq
    (show r ≤ (segment n (r+2) \ U).card by omega)
  exact hit M (K (mem_powersetCard.mpr ⟨sub.trans sdiff_subset,sz⟩))
    (Disjoint.mono_left sub sdiff_disjoint)

lemma Persists.closed (A : Persists n r b P) (hr : 0 < r)
    (L : Legal F r) (K : Core F r) (bound : b ≤ F.card) (bad : ¬P F) :
    ∃ G : Family n, G.card = F.card ∧ Game G r ∧ Core G r ∧ ¬P G := by
  let Q (G : Family n) := G.card = F.card ∧ Legal G r ∧ Core G r ∧ ¬P G
  obtain ⟨G,⟨hc,lg,kg,ng⟩,mi⟩ := min_choice Q (F:=F) ⟨rfl,L,K,bad⟩
  refine ⟨G,hc,⟨hr,?_,lg.unif,lg.free⟩,kg,ng⟩
  intro i j ij a ha ja ia
  by_contra hb
  exact (weight_shift_lt i j ij G a ha ja ia hb).not_ge
    (mi _ ⟨(card_shift i j G).trans hc,lg.move ij.ne,kg.shifted ij,
      fun p => ng (A.moves G lg (by omega) i j ij.ne p)⟩)

theorem Persists.apply (A : Persists n r b P) (hn : r+2 ≤ n) (hr : 0 < r)
    (check : ∀ G : Family n, Game G r → (outs G).Nonempty → b ≤ G.card → P G)
    (L : Legal F r) (C : LargeCover F) (bound : b ≤ F.card) : P F := by
  by_contra bad
  let Q (H : Family n) := H.card = F.card ∧ Legal H r ∧ LargeCover H ∧ ¬P H
  obtain ⟨H,⟨hc,lh,ch,nh⟩,mi⟩ := min_choice Q (F:=F) ⟨rfl,L,C,bad⟩
  have outside {G : Family n} (Glarge : LargeCover G) : (outs G).Nonempty := by
    have h := Glarge (segment n 2) (segment_count (show 2 ≤ n by omega)).le
    unfold Hits at h
    push Not at h
    obtain ⟨a,ha,d⟩ := h
    refine ⟨a,mem_filter.mpr ⟨ha,(empty_prefix _ _).mpr ?_⟩⟩
    exact fun x hx => le_of_not_gt (fun t => disjoint_left.mp d hx (segment_mem.mpr t))
  by_cases sh : IsLeftShifted H
  · exact nh (check H ⟨hr,sh,lh.unif,lh.free⟩ (outside ch) (by omega))
  unfold IsLeftShifted at sh
  push Not at sh
  obtain ⟨i,j,ij,a,ha,ja,ia,hb⟩ := sh
  have drop : ¬ LargeCover (shift i j H) := fun hc' =>
    (weight_shift_lt i j ij H a ha ja ia hb).not_ge
      (mi _ ⟨(card_shift i j H).trans hc,lh.move ij.ne,hc',
        fun p => nh (A.moves H lh (by omega) i j ij.ne p)⟩)
  obtain ⟨W,hw,wi⟩ := old_or_three ij.ne ch drop
  obtain ⟨σ,e⟩ := Equiv.Perm.exists_map_finset_eq W (segment n 3)
    (hw.trans (segment_count (by omega)).symm)
  have w := wi.rename_to σ
  rw [e] at w
  have hb' : b ≤ (rename σ H).card := by rw [rename_size];omega
  obtain ⟨J,cj,lj,wj,sj,nj⟩ := A.localized (lh.rename_to σ) w hb'
    (fun p => nh (A.names H σ p))
  obtain ⟨K,sub,lk,wk⟩ := fill_core hn hr lj wj sj
  have floor : b ≤ J.card := by omega
  have nk : ¬P K := fun p => nj (A.enlarge J K sub floor lk wk p)
  obtain ⟨G,cg,lg,kg,ng⟩ := A.closed hr lk wk (floor.trans (card_le_card sub)) nk
  exact ng (check G lg (outside (kg.large hn)) (by rw [cg];exact floor.trans (card_le_card sub)))

#print axioms Persists.apply
end Three
