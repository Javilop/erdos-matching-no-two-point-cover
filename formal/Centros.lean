import Enlace

open Finset Erdos1020Proof
namespace Three
variable {n k r : ℕ}

def outs (F : Family n) : Family n := F.filter fun a => occ a 2 = 0

lemma empty_prefix (a : Edge n) (t : ℕ) :
    occ a t = 0 ↔ ∀ x ∈ a, t ≤ x.val := by
  simp [occ,cut,Finset.filter_eq_empty_iff]

lemma outs_part (F : Family (n+1)) (b : Bool) (hn : 2 ≤ n) :
    outs (part F b) = part (outs F) b := by
  ext a
  simp only [outs,mem_filter,mem_part,empty_prefix]
  apply and_congr_right
  intro _
  constructor
  · intro h x
    induction x using Fin.lastCases with
    | last => intro _; exact hn
    | cast i => simpa only [lower_in,Fin.val_castSucc] using h i
  · intro h x hx
    exact h x.castSucc (lower_in.mpr hx)

lemma lifted_replace (a : Edge n) (b : Bool) (i j : Fin n) :
    lifted b (insert i (a.erase j)) = insert i.castSucc ((lifted b a).erase j.castSucc) := by
  ext x
  induction x using Fin.lastCases with
  | last =>
    have ne (v : Fin n) : Fin.last n ≠ v.castSucc :=
      fun h => v.isLt.ne (congrArg Fin.val h.symm)
    cases b <;> simp [lifted,ne]
  | cast t => simp only [lower_in,mem_insert,mem_erase,Fin.castSucc_inj,ne_eq]

lemma part_shifted {F : Family (n+1)} (sh : IsLeftShifted F) (b : Bool) :
    IsLeftShifted (part F b) := by
  intro i j ij e he hj hi
  rw [mem_part,lifted_replace]
  exact sh i.castSucc j.castSucc (by simpa) _ (mem_part.mp he)
    (lower_in.mpr hj) (by rwa [lower_in])

def meetFamily (C : Edge n) (r : ℕ) : Family n :=
  (univ : Finset (Fin n)).powersetCard r \ (univ \ C).powersetCard r

lemma meet_mem {a C : Edge n} : a ∈ meetFamily C r ↔ a.card = r ∧ ¬ Disjoint a C := by
  have he : a ⊆ univ \ C ↔ Disjoint a C := by
    simp [subset_iff,disjoint_left]
  simp only [meetFamily,mem_sdiff,mem_powersetCard,subset_univ,true_and,he]
  tauto

lemma meet_count {C : Edge n} (hc : C.card = 2) : (meetFamily C r).card = star n r := by
  unfold meetFamily star
  rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset),card_powersetCard,card_powersetCard,
    card_sdiff_of_subset (subset_univ C),card_univ,Fintype.card_fin,hc]

/-- Initial segment of length t. -/
def segment (n t : ℕ) : Edge n := univ.filter (fun x => x.val < t)

@[simp] lemma segment_mem {x : Fin n} {t : ℕ} : x ∈ segment n t ↔ x.val < t := by simp [segment]

lemma segment_count {t : ℕ} (ht : t ≤ n) : (segment n t).card = t := by
  apply Eq.trans _ (card_range t)
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact mem_range.mpr (segment_mem.mp hi)
  · intro _ _ _ _ e; exact Fin.ext e
  · intro i hi
    have H := mem_range.mp hi
    exact ⟨⟨i,H.trans_le ht⟩,segment_mem.mpr H,rfl⟩

lemma outs_eq {F : Family n} (u : ∀ a ∈ F, a.card = r) :
    outs F = F \ meetFamily (segment n 2) r := by
  ext a
  simp only [outs,mem_filter,mem_sdiff,meet_mem]
  apply and_congr_right
  intro ha
  simp [u a ha,empty_prefix,disjoint_left]
  exact ⟨fun h _ hx => h _ hx,fun h _ hx => h hx⟩

def distance (F H : Family n) := (F \ H).card + (H \ F).card

lemma distance_id (F H : Family n) :
    distance F H + F.card = H.card + 2 * (F \ H).card := by
  have h := card_sdiff_add_card_inter F H
  have k := card_sdiff_add_card_inter H F
  rw [inter_comm] at k
  unfold distance
  omega


lemma games {F : Family (n+1)} (G : Game F (r+1)) (hr : 0 < r)
    (cap : 3*(r+1) ≤ n+1) : Game (part F false) (r+1) ∧ Game (part F true) r := by
  constructor
  · refine ⟨G.pos,part_shifted G.sh false,?_,part_free G cap false⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)
  · refine ⟨hr,part_shifted G.sh true,?_,part_free G cap true⟩
    intro a ha
    simpa [lifted] using G.uniform _ (mem_part.mp ha)

end Three
