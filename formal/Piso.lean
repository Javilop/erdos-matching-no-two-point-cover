import Escalera

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

def clique (n r : ℕ) := (segment n (3*r-1)).powersetCard r

lemma clique_size (hn : 3*r-1 ≤ n) :
    (clique n r).card = (3*r-1).choose r := by
  rw [clique,card_powersetCard,segment_count hn]

lemma clique_ok (hr : 2 ≤ r) (hn : 3*r-1 ≤ n) :
    Legal (clique n r) r ∧ LargeCover (clique n r) := by
  have h := segment_count hn
  let C := segment n (3*r-1)
  have size : C.card = 3*r-1 := h
  refine ⟨⟨fun _ ha => (mem_powersetCard.mp ha).2,?_⟩,?_⟩
  · rintro ⟨M,sub,Msz,dis⟩
    have sm : M.biUnion id ⊆ C := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (sub ha)).1 hx
    have le := card_le_card sm
    have u : ∀ a ∈ M, (id a).card = r := fun _ ha =>
      (mem_powersetCard.mp (sub ha)).2
    rw [card_biUnion dis, sum_const_nat u, Msz, size] at le
    omega
  · intro U u cov
    have lo := le_card_sdiff U C
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show r ≤ (C \ U).card by omega)
    have am : A ∈ clique n r := mem_powersetCard.mpr
      ⟨fun _ hx => (mem_sdiff.mp (sub hx)).1,sz⟩
    exact cov A am (disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (sub hx)).2))

def NontrivialValue (n r b : ℕ) : Prop :=
  (∀ F : Family n, Legal F r → LargeCover F → F.card ≤ b) ∧
   ∃ F : Family n, Legal F r ∧ LargeCover F ∧ F.card = b

lemma clique_exact (hr : 2 ≤ r) (hn : 3*r-1 ≤ n) (hb : r+2 ≤ n)
    (h : ∀ F : Family n, Game F r → (outs F).Nonempty → F.card ≤ (3*r-1).choose r) :
    NontrivialValue n r ((3*r-1).choose r) := by
  have hh := clique_ok hr hn
  refine ⟨?_,clique n r,hh.1,hh.2,clique_size hn⟩
  intro F L C
  obtain ⟨H,sz,G,O⟩ := shifted_nontrivial hb (by omega) L C
  exact sz.trans (h H G O)

end Three
