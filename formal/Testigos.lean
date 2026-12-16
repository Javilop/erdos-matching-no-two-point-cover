import Cobertura

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

variable {F : Family n} {C : Edge n} {i j : Fin n}

lemma outside_inter {a : Edge n} (hi : i ∉ C) (hj : j ∉ C) :
    insert i (a.erase j) ∩ C = a ∩ C := by
  ext x
  by_cases xi : x = i
  · subst x; simp [hi]
  by_cases xj : x = j
  · subst x; simp [hj]
  simp [xi,xj]

lemma Witnesses.move (L : Witnesses F C) (ne : i ≠ j) (hi : i ∉ C) (hj : j ∉ C) :
    Witnesses (shift i j F) C := by
  have inv (e : Edge n) : UV.compress {i} {j} e ∩ C = e ∩ C := by
    rw [compress_singleton_eq i j ne]
    split
    · exact outside_inter hi hj
    · rfl
  constructor
  · intro a ha dis
    rcases UV.mem_compression.mp ha with h|⟨_,b,hb,rfl⟩
    · exact L.cover a h.1 dis
    · rw [disjoint_iff_inter_eq_empty,inv] at dis
      exact L.cover b hb (disjoint_iff_inter_eq_empty.mpr dis)
  · intro w hw
    obtain ⟨a,ha,e⟩ := L.single w hw
    exact ⟨_,UV.compress_mem_compression ha,(inv a).trans e⟩

def LocalShift (F : Family n) (C : Edge n) :=
  ∀ i j : Fin n, i < j → i ∉ C → j ∉ C →
    ∀ a ∈ F, j ∈ a → i ∉ a → insert i (a.erase j) ∈ F

lemma witness_shift (L : Legal F r) (U : Witnesses F C) :
    ∃ G, G.card = F.card ∧ Legal G r ∧ Witnesses G C ∧ LocalShift G C := by
  let P (G : Family n) := G.card = F.card ∧ Legal G r ∧ Witnesses G C
  obtain ⟨G,⟨hc,lg,ug⟩,mi⟩ := min_choice P (F := F) ⟨rfl,L,U⟩
  refine ⟨G,hc,lg,ug,?_⟩
  intro i j ij hi hj a ha ja ia
  by_contra hb
  exact (weight_shift_lt i j ij G a ha ja ia hb).not_ge
    (mi _ ⟨(card_shift i j G).trans hc,lg.move ij.ne,ug.move ij.ne hi hj⟩)

lemma core_single (hn : r+2 ≤ n) (hr : 0 < r)
    (L : Legal F r) (U : Witnesses F (segment n 3)) (S : LocalShift F (segment n 3))
    {a : Edge n} (ha : a ⊆ segment n (r+2)) (sz : a.card = r)
    {w : Fin n} (he : a ∩ segment n 3 = {w}) : a ∈ F := by
  let W := segment n 3
  let T := segment n (r+2)
  have sw : W ⊆ T := fun _ h => segment_mem.mpr ((segment_mem.mp h).trans_le (by omega))
  have hw : w ∈ W := (mem_inter.mp (show w ∈ a ∩ W from he.symm ▸ mem_singleton_self _)).2
  obtain ⟨z,hz,h0⟩ := U.single w hw
  let I := F.filter fun e => e ∩ W = {w}
  obtain ⟨b,hb,hbmin⟩ := exists_min_image I (fun e => ∑ x ∈ e, x.val)
    ⟨z,mem_filter.mpr ⟨hz,h0⟩⟩
  obtain ⟨bf,bw⟩ := mem_filter.mp hb
  have bc := L.unif b bf
  have bsub : b ⊆ T := by
    by_contra h
    obtain ⟨j,hj,hjt⟩ := not_subset.mp h
    have hjw : j ∉ W := fun x => hjt (sw x)
    have hmiss : ¬ a ⊆ b := by
      intro h1
      have h2 := eq_of_subset_of_card_le h1 (by omega)
      exact hjt (ha (h2.symm ▸ hj))
    obtain ⟨i,hi,hib⟩ := not_subset.mp hmiss
    have hiw : i ∉ W := by
      intro h1
      have h2 : i ∈ b ∩ W := by rw [bw,← he]; exact mem_inter.mpr ⟨hi,h1⟩
      exact hib (mem_inter.mp h2).1
    have hjt' : r+2 ≤ j.val := le_of_not_gt (fun h => hjt (segment_mem.mpr h))
    have hij : i < j := (segment_mem.mp (ha hi)).trans_le hjt'
    have mem : insert i (b.erase j) ∈ I := mem_filter.mpr
      ⟨S i j hij hiw hjw b bf hj hib,(outside_inter hiw hjw).trans bw⟩
    have le := hbmin _ mem
    have hne : i ∉ b.erase j := fun h => hib (mem_of_mem_erase h)
    rw [sum_insert hne] at le
    have e := add_sum_erase b (fun x : Fin n => x.val) hj
    change i.val < j.val at hij
    omega
  have top : b ∪ W = T := by
    apply eq_of_subset_of_card_le (union_subset bsub sw)
    have h := card_union_add_card_inter b W
    rw [bw,card_singleton] at h
    have ws : W.card = 3 := segment_count (by omega)
    have ts : T.card = r+2 := segment_count hn
    omega
  have hsub : a ⊆ b := by
    intro x hx
    have ht : x ∈ b ∪ W := top.symm ▸ ha hx
    rcases mem_union.mp ht with h|h
    · exact h
    · have h2 : x ∈ b ∩ W := by rw [bw,← he]; exact mem_inter.mpr ⟨hx,h⟩
      exact (mem_inter.mp h2).1
  rwa [eq_of_subset_of_card_le hsub (by omega)]

#print axioms core_single
end Three
