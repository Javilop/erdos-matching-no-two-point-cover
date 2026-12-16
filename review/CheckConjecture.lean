import MainFK

/-!
Comparison with Frankl and Kupavskii, arXiv:1607.06122, Conjecture 3 at s = 2.
Here r denotes their uniformity k. The finset over which the supremum is taken
contains every integer i from 2 through r. The separate term hmBound is the
cardinality of the Hilton–Milner construction, proved in ModeloHM and MaxHM.
-/

open Finset Erdos1020Proof
namespace Three.FK.Review
open Three.Low

variable {n r i : ℕ}

def Ai (n r i : ℕ) : Family n :=
  ((univ : Edge n).powersetCard r).filter (fun A => i ≤ (A ∩ segment n (3*i-1)).card)

theorem mem_Ai {A : Edge n} :
    A ∈ Ai n r i ↔ A.card = r ∧ i ≤ (A ∩ segment n (3*i-1)).card := by
  simp [Ai]

theorem admissible_Ai (hi : 2 ≤ i) (ir : i ≤ r) (hn : 3*r ≤ n) :
    Legal (Ai n r i) r ∧ LargeCover (Ai n r i) := by
  let T := segment n (3*i-1)
  have size : T.card = 3*i-1 := segment_count (by omega)
  refine ⟨⟨fun _ h => (mem_Ai.mp h).1,?_⟩,?_⟩
  · rintro ⟨M,sub,sz,dis⟩
    have ds : (↑M : Set (Edge n)).PairwiseDisjoint (fun a => a ∩ T) := by
      intro a ha b hb ne
      exact Disjoint.mono inter_subset_left inter_subset_left (dis ha hb ne)
    have inc : M.biUnion (fun a => a ∩ T) ⊆ T := by
      intro x h
      obtain ⟨a,_,he⟩ := mem_biUnion.mp h
      exact (mem_inter.mp he).2
    have le : 3*i ≤ T.card := by
      calc
        3*i = ∑ _ ∈ M, i := by simp [sz]
        _ ≤ ∑ a ∈ M, (a ∩ T).card := sum_le_sum fun _ ha => (mem_Ai.mp (sub ha)).2
        _ = _ := (card_biUnion ds).symm
        _ ≤ _ := card_le_card inc
    omega
  intro C hc all
  have room : i ≤ (T \ C).card := by have := le_card_sdiff C T;omega
  obtain ⟨L,sub,ll⟩ := exists_subset_card_eq room
  have inc : L ⊆ univ \ C := fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (sub h)).2⟩
  have wide : r ≤ (univ \ C).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
  obtain ⟨E,he,hc',sz⟩ := exists_subsuperset_card_eq inc (ll.le.trans ir) wide
  have ee : L ⊆ E ∩ T := fun _ h => mem_inter.mpr ⟨he h, (mem_sdiff.mp (sub h)).1⟩
  apply all E (mem_Ai.mpr ⟨sz,ll.ge.trans (card_le_card ee)⟩)
  exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (hc' h)).2

def envelope (n r : ℕ) : ℕ :=
  max (hmBound n r) ((Finset.Icc 2 r).sup fun i => (Ai n r i).card)

theorem equality (hr : 2 ≤ r) (hn : 3*r ≤ n) : restricted n r = envelope n r := by
  have compare : ∀ F : Family n, Legal F r → LargeCover F → F.card ≤ restricted n r := by
    rw [restricted_of_value (value bases hr hn)]
    exact (value bases hr hn).1
  apply le_antisymm
  · have ar : clique n r ⊆ Ai n r r := by
      intro a h
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
      exact mem_Ai.mpr ⟨sz,by rw [inter_eq_left.mpr sub,sz]⟩
    have a2 : thick (segment n 5) r ⊆ Ai n r 2 :=
      fun _ h => mem_Ai.mpr (mem_thick.mp h)
    have pay : ∀ i ∈ Finset.Icc 2 r, (Ai n r i).card ≤ envelope n r := by
      intro i e
      exact (le_sup (f:=fun a => (Ai n r a).card) e).trans (le_max_right _ _)
    have cv := (card_le_card ar).trans (pay r (mem_Icc.mpr ⟨hr,le_rfl⟩))
    rw [clique_size (by omega)] at cv
    have tv := (thick_large (r:=r) (segment_count (n:=n) (show 5 ≤ n by omega))).trans
      ((card_le_card a2).trans (pay 2 (mem_Icc.mpr ⟨le_rfl,hr⟩)))
    have hv : hmBound n r ≤ envelope n r := le_max_left _ _
    rw [maximum_restricted hr hn]
    split
    · rename_i h
      simpa only [h] using cv
    split
    · exact tv
    rw [show n-r-2=n-(r+2) by omega]
    exact hv
  apply max_le
  · obtain _ | k := r
    · omega
    obtain ⟨F,L,C,q⟩ := lower_hm (k:=k) (n:=n) (by omega) (by omega)
    have ub := compare F L C
    unfold hmBound
    rw [Nat.add_sub_cancel]
    omega
  apply Finset.sup_le
  intro i e
  obtain ⟨hi,ir⟩ := mem_Icc.mp e
  exact compare _ (admissible_Ai hi ir hn).1 (admissible_Ai hi ir hn).2

theorem conjecture_three_matching_two (hr : 2 ≤ r) (hn : 3*r ≤ n) :
    Hypergraph.extremalNumber n r (fun F => F.HasHypergraphMatching 2 ∧
      ¬ F.HasHypergraphMatching 3 ∧ ∀ C : Edge n, C.card ≤ 2 → ∃ A ∈ F, Disjoint A C) =
      max (hmBound n r) ((Finset.Icc 2 r).sup fun i => (Ai n r i).card) := by
  rw [maximum_exact hr hn,← maximum_restricted hr hn]
  exact equality hr hn

#print axioms admissible_Ai
#print axioms equality
#print conjecture_three_matching_two
#print axioms conjecture_three_matching_two
end Three.FK.Review
